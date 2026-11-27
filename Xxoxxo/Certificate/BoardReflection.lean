/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

import Xxoxxo.Board
import Xxoxxo.Certificate.Kernel
public meta import Xxoxxo.Certificate.Reflection

/-!
# Proof-producing evaluation of concrete boards

Each word row specifies legal fragment pairs and the values of the resulting options.
The kernel computes the legal fragment lists from the word and checks each option value
using the previously certified values of its two shorter words and their sum.
-/

namespace Xxoxxo.Certificate

noncomputable section

private def fragmentOptions (pairs : List (Word × Word)) : List Game.{0} :=
  pairs.map fun pair ↦ gameAdd (value pair.1) (value pair.2)

private theorem fragmentOptions_nil : fragmentOptions [] = [] := rfl

private theorem fragmentOptions_cons (first second : Word) (pairs : List (Word × Word))
    (a b c : Game.{0}) (options : List Game.{0}) (ha : value first = a) (hb : value second = b)
    (hsum : gameAdd a b = c) (htail : fragmentOptions pairs = options) :
    fragmentOptions ((first, second) :: pairs) = c :: options := by
  change gameAdd (value first) (value second) :: fragmentOptions pairs = c :: options
  rw [ha, hb, hsum, htail]

private theorem certifyWordOptions (w : Word) (p : Stone) (pairs : List (Word × Word))
    (options : List Game.{0}) (hparts : fragments w p = pairs)
    (hoptions : fragmentOptions pairs = options) : optionValues value w p = options := by
  change fragmentOptions (fragments w p) = options
  rw [hparts, hoptions]

private theorem certifyWordValue (w : Word) (L R : List Game.{0}) (g : Game.{0})
    (hL : optionValues value w .x = L) (hR : optionValues value w .o = R)
    (hgame : gameFromOptions L R = g) : value w = g := by
  rw [value_eq_gameFromOptions, hL, hR, hgame]

end

public meta section

open Lean Elab Command

private def stoneType : Expr := mkConst ``Stone
private def wordType : Expr := listType stoneType 0
private def fragmentType : Expr := mkApp2 (mkConst ``Prod [0, 0]) wordType wordType

private def stoneExpr (left : Bool) : Expr := mkConst (if left then ``Stone.x else ``Stone.o)

private def wordName (n : Nat) : Name := .num `Xxoxxo.Certificate.word n
private def wordValueName (n : Nat) : Name := .num `Xxoxxo.Certificate.wordValue n
private def wordOptionsName (n : Nat) (left : Bool) : Name :=
  .num (if left then `Xxoxxo.Certificate.leftOptions else `Xxoxxo.Certificate.rightOptions) n

/-- The literal Clobber word named by a certificate row. -/
def wordNode (n : Nat) : Expr := mkConst (wordName n)

private def proofAndRhs (name : Name) : CommandElabM (Expr × Expr) := do
  let some info := (← getEnv).find? name | throwError "missing earlier word certificate {name}"
  let #[_, _, rhs] := info.type.getAppArgs | throwError "invalid word certificate {name}"
  return (mkConst name, rhs)

/-- The proof of the word's value and the resulting game node. -/
def wordValueProof (n : Nat) : CommandElabM (Expr × Expr) := proofAndRhs (wordValueName n)

/-- The proof of the word's option list and the literal list. `true` selects Left. -/
def wordOptionsProof (n : Nat) (left : Bool) : CommandElabM (Expr × Expr) :=
  proofAndRhs (wordOptionsName n left)

private structure EvaluatedOptions where
  pairs : Expr
  options : Expr
  proof : Expr

private def evaluateOptions : List Nat → CommandElabM EvaluatedOptions
  | [] => return ⟨listExpr fragmentType 0 [], gameList [], mkConst ``fragmentOptions_nil⟩
  | first :: second :: rest => do
    let firstWord := wordNode first
    let secondWord := wordNode second
    let (ha, a) ← wordValueProof first
    let (hb, b) ← wordValueProof second
    let (hsum, c) ← sumProof (← nodeIndex a) (← nodeIndex b)
    let tail ← evaluateOptions rest
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) wordType wordType firstWord secondWord
    return {
      pairs := listCons fragmentType 0 pair tail.pairs
      options := listCons gameType gameLevel c tail.options
      proof := mkAppN (mkConst ``fragmentOptions_cons)
        #[firstWord, secondWord, tail.pairs, a, b, c, tail.options, ha, hb, hsum, tail.proof]
    }
  | _ => throwError "expected pairs of fragment word IDs"

private def declareWordOptions (n : Nat) (left : Bool) (ids : List Nat) :
    CommandElabM (Expr × Expr) := do
  let options ← evaluateOptions ids
  let word := wordNode n
  let stone := stoneExpr left
  let name := wordOptionsName n left
  let actual := mkApp3 (mkConst ``optionValues) (mkConst ``value) word stone
  let type := equality (listType gameType gameLevel) gameLevel actual options.options
  let hparts := reflexivity (listType fragmentType 0) 0 options.pairs
  let proof := mkApp6 (mkConst ``certifyWordOptions)
    word stone options.pairs options.options hparts options.proof
  declareTheorem name type proof
  return (mkConst name, options.options)

private def declareWord (line : String) : CommandElabM Unit := do
  let [index, letters, raw, result, left, right] := line.splitOn ";"
    | throwError "expected a word ID, a word, two game IDs, and the two lists of fragment pairs"
  let n ← readNat index
  let letters ← letters.toList.mapM fun c => do
    match c with
    | 'x' => pure (stoneExpr true)
    | 'o' => pure (stoneExpr false)
    | _ => throwError "invalid letter {c} in a Clobber word"
  liftCoreM <| Lean.addDecl (.defnDecl {
    name := wordName n, type := wordType, value := listExpr stoneType 0 letters,
    levelParams := [], hints := .abbrev, safety := .safe
  }) (forceExpose := true)
  let (hL, L) ← declareWordOptions n true (← readIds left)
  let (hR, R) ← declareWordOptions n false (← readIds right)
  let result ← readNat result
  let word := wordNode n
  let proof := mkAppN (mkConst ``certifyWordValue)
    #[word, L, R, gameNode result, hL, hR, nodeEquality (← readNat raw) result]
  declareTheorem (wordValueName n)
    (equality gameType gameLevel (mkApp (mkConst ``value) word) (gameNode result)) proof

elab "game_certificate_words " input:str : command => runRows input.getString declareWord

end

end Xxoxxo.Certificate
