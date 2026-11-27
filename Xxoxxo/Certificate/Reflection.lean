/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

import Xxoxxo.Certificate.Kernel
public meta import Lean

/-!
# Proof-producing commands for game certificates

The generator supplies option lists, comparison witnesses and proposed sums. The commands
translate those rows into definitions and proof terms. Lean's kernel checks each row using
the corresponding proof rule in `Certificate.Kernel`.
-/

public meta section

namespace Xxoxxo.Certificate

open Lean Elab Command

/-- `Game.{0}` is a type in universe 1. -/
def gameLevel : Level := 1
def gameType : Expr := mkConst ``Game [0]

def listType (type : Expr) (level : Level) : Expr :=
  mkApp (mkConst ``List [level]) type

private def listNil (type : Expr) (level : Level) : Expr :=
  mkApp (mkConst ``List.nil [level]) type

def listCons (type : Expr) (level : Level) (head tail : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [level]) type head tail

def listExpr (type : Expr) (level : Level) (entries : List Expr) : Expr :=
  entries.foldr (listCons type level) (listNil type level)

def gameList : List Expr → Expr := listExpr gameType gameLevel

def equality (type : Expr) (level : Level) (left right : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [level.succ]) type left right

def reflexivity (type : Expr) (level : Level) (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [level.succ]) type e

def mkGame (left right : Expr) : Expr :=
  mkApp2 (mkConst ``gameFromOptions [0]) left right

private def nodeName : Nat → Name
  | 0 => ``zeroNode
  | 1 => ``starNode
  | 2 => ``upNode
  | n => .num `Xxoxxo.Certificate.gameNode n

def gameNode (n : Nat) : Expr := mkConst (nodeName n)

private def comparisonName (a b : Nat) : Name :=
  .num (.num `Xxoxxo.Certificate.comparison a) b

private def sumName (a b : Nat) : Name := .num (.num `Xxoxxo.Certificate.sum a) b

def readNat (string : String) : CommandElabM Nat :=
  string.toNat?.elim (throwError "expected a natural number, got {string}") pure

def readIds (string : String) : CommandElabM (List Nat) :=
  if string.isEmpty then pure [] else (string.splitOn " ").mapM readNat

private def readGameList (string : String) : CommandElabM Expr :=
  (gameList ∘ List.map gameNode) <$> readIds string

def runRows (input : String) (process : String → CommandElabM Unit) :
    CommandElabM Unit := do
  for line in input.splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.isEmpty do
      try process line
      catch error => throwError "certificate row '{line}':{Format.line}{error.toMessageData}"

def declareTheorem (name : Name) (type proof : Expr) : CommandElabM Unit :=
  liftCoreM <| Lean.addDecl (.thmDecl {name, type, value := proof, levelParams := []})

private def declareNode (line : String) : CommandElabM Unit := do
  let [index, left, right] := line.splitOn ";"
    | throwError "expected a node index and two option lists"
  let name := nodeName (← readNat index)
  let value := mkGame (← readGameList left) (← readGameList right)
  liftCoreM <| Lean.addDecl (.defnDecl {
    name, type := gameType, value, levelParams := [], hints := .abbrev, safety := .safe
  }) (forceExpose := true)

private structure Shape where
  left : Expr
  right : Expr

private def shape (index : Nat) : CommandElabM Shape := do
  let some (.defnInfo info) := (← getEnv).find? (nodeName index)
    | throwError "missing definition for game node {index}"
  let #[left, right] := info.value.getAppArgs
    | throwError "invalid definition for game node {index}"
  return ⟨left, right⟩

private partial def entries (list : Expr) : CommandElabM (List Expr) := do
  match list.getAppFn.constName?, list.getAppArgs with
  | some ``List.nil, #[_] => return []
  | some ``List.cons, #[_, head, tail] => return head :: (← entries tail)
  | _, _ => throwError "invalid game option list"

/-- An indexed option and the reflexivity proof for the concrete list lookup. -/
def optionAt (list : Expr) (index : Nat) : CommandElabM (Expr × Expr) := do
  let options ← entries list
  let some option := options[index]? | throwError "option index {index} out of bounds"
  let someOption := mkApp2 (mkConst ``Option.some [gameLevel]) gameType option
  let proof := reflexivity (mkApp (mkConst ``Option [gameLevel]) gameType) gameLevel someOption
  return (proof, option)

def nodeIndex (game : Expr) : CommandElabM Nat := do
  match game.constName? with
  | some ``zeroNode => return 0
  | some ``starNode => return 1
  | some ``upNode => return 2
  | some (.num `Xxoxxo.Certificate.gameNode n) => return n
  | _ => throwError "expected a certificate game node"

def comparison (a b : Nat) : Expr :=
  if a == b then mkApp (mkConst ``reflexive) (gameNode a) else mkConst (comparisonName a b)

def nodeEquality (a b : Nat) : Expr :=
  if a == b then reflexivity gameType gameLevel (gameNode a)
  else mkApp4 (mkConst ``equal_of_mutual) (gameNode a) (gameNode b)
    (comparison a b) (comparison b a)

private partial def everyProof (against : Expr) (list : Expr)
    (proof : Expr → CommandElabM Expr) : CommandElabM Expr := do
  match list.getAppFn.constName?, list.getAppArgs with
  | some ``List.nil, #[_] => return mkApp (mkConst ``Every.nil) against
  | some ``List.cons, #[_, head, tail] =>
    return mkApp5 (mkConst ``Every.cons) against head tail (← proof head)
      (← everyProof against tail proof)
  | _, _ => throwError "invalid game option list"

private def declareComparison (line : String) : CommandElabM Unit := do
  let first :: second :: rule := line.splitOn " "
    | throwError "expected a comparison pair"
  let a ← readNat first
  let b ← readNat second
  let lhs ← shape a
  let rhs ← shape b
  let shapeArgs := #[lhs.left, lhs.right, rhs.left, rhs.right]
  let (relation, proof) ← match rule with
    | [] => do
      let leftProof ← everyProof (mkApp (mkConst ``AgainstLeft) (gameNode b)) lhs.left
        fun x => return comparison b (← nodeIndex x)
      let rightProof ← everyProof (mkApp (mkConst ``AgainstRight) (gameNode a)) rhs.right
        fun x => return comparison (← nodeIndex x) a
      pure (``GameLE, mkAppN (mkConst ``compare_yes) (shapeArgs ++ #[leftProof, rightProof]))
    | [side, position] => do
      let i ← readNat position
      let isLeft := side == "l"
      unless isLeft || side == "r" do throwError "expected a Left or Right refutation"
      let (hi, x) ← optionAt (if isLeft then lhs.left else rhs.right) i
      let target ← nodeIndex x
      let h := if isLeft then comparison b target else comparison target a
      let ruleName := if isLeft then ``compare_no_left else ``compare_no_right
      pure (``NoGameLE, mkAppN (mkConst ruleName) (shapeArgs ++ #[mkNatLit i, x, hi, h]))
    | _ => throwError "invalid comparison rule"
  declareTheorem (comparisonName a b) (mkApp2 (mkConst relation) (gameNode a) (gameNode b)) proof

def gameSum (a b : Expr) : Expr := mkApp2 (mkConst ``gameAdd) a b

private def orderedSumProof (a b : Nat) : CommandElabM (Expr × Expr) := do
  if a == 0 then return (mkApp (mkConst ``add_zeroNode) (gameNode b), gameNode b)
  let name := sumName a b
  let some info := (← getEnv).find? name
    | throwError "missing earlier sum for nodes {a} and {b}"
  let #[_, _, result] := info.type.getAppArgs
    | throwError "invalid earlier sum for nodes {a} and {b}"
  return (mkConst name, result)

/-- A previously certified sum, with its result node and its original summand order. -/
def sumProof (a b : Nat) : CommandElabM (Expr × Expr) := do
  if a ≤ b then
    orderedSumProof a b
  else
    let (proof, result) ← orderedSumProof b a
    return (mkApp4 (mkConst ``add_flip) (gameNode b) (gameNode a) result proof, result)

private def addOptionProof (pairs : List (Expr × Expr)) :
    CommandElabM (Expr × Expr × Expr) := do
  match pairs with
  | [] =>
    let nil := gameList []
    return (nil, nil, reflexivity (listType gameType gameLevel) gameLevel nil)
  | (a, b) :: tail =>
    let (fromTail, toTail, tailProof) ← addOptionProof tail
    let (proof, result) ← sumProof (← nodeIndex a) (← nodeIndex b)
    let sum := gameSum a b
    return (listCons gameType gameLevel sum fromTail, listCons gameType gameLevel result toTail,
      mkApp6 (mkConst ``game_list_cons) sum result fromTail toTail proof tailProof)

private def declareSum (line : String) : CommandElabM Unit := do
  let [a, b, raw, result] ← (line.splitOn " ").mapM readNat
    | throwError "expected two summands, the unreduced sum, and the proposed result"
  let lhs ← shape a
  let rhs ← shape b
  let orderedOptions (left right : Expr) := do
    let first := (← entries left).map (·, gameNode b)
    let second := (← entries right).map (gameNode a, ·)
    pure (first ++ second)
  let (_, left, leftProof) ← addOptionProof (← orderedOptions lhs.left rhs.left)
  let (_, right, rightProof) ← addOptionProof (← orderedOptions lhs.right rhs.right)
  let proof := mkAppN (mkConst ``add_certificate)
    #[lhs.left, lhs.right, rhs.left, rhs.right, left, right, gameNode result,
      leftProof, rightProof, nodeEquality raw result]
  declareTheorem (sumName a b) (equality gameType gameLevel (gameSum (gameNode a) (gameNode b))
    (gameNode result)) proof

elab "game_certificate_nodes " input:str : command => runRows input.getString declareNode
elab "game_certificate_comparisons " input:str : command =>
  runRows input.getString declareComparison
elab "game_certificate_sums " input:str : command => runRows input.getString declareSum

end Xxoxxo.Certificate
