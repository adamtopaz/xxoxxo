/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Background
public import Xxoxxo.Affine.Patterns
public import Xxoxxo.Certificate.Kernel
public import Xxoxxo.Board
public meta import Xxoxxo.Certificate.BoardReflection

/-! # Common proof construction for the affine certificates -/

namespace Xxoxxo.Affine

open Xxoxxo.Certificate

public section

theorem equal_word_values (w z : Word) (a b : Game.{0}) (hw : value w = a)
    (hz : value z = b) (h : a = b) : value w = value z :=
  hw.trans (h.trans hz.symm)

end

public meta section

open Lean Elab Command

/-- A game and its previously proved certificate equation. -/
structure CertifiedGame where
  proof : Expr
  game : Expr

def certifiedValue (word : Nat) : CommandElabM CertifiedGame := do
  let (proof, game) ← wordValueProof word
  return ⟨proof, game⟩

def certifiedSum (a b : Expr) : CommandElabM CertifiedGame := do
  let (proof, game) ← sumProof (← nodeIndex a) (← nodeIndex b)
  return ⟨proof, game⟩

def certifiedMultiple (upId : Nat) : Nat → CommandElabM CertifiedGame
  | 0 => return ⟨mkConst ``multiple_zero, gameNode 0⟩
  | n + 1 => do
    let last ← certifiedMultiple upId n
    let sum ← certifiedSum last.game (gameNode upId)
    return ⟨mkApp5 (mkConst ``multiple_succ) (mkNatLit n)
      last.game sum.game last.proof sum.proof, sum.game⟩

def gamesEqual (a b : Expr) : CommandElabM Expr :=
  return nodeEquality (← nodeIndex a) (← nodeIndex b)

def gamesLE (a b : Expr) : CommandElabM Expr :=
  return comparison (← nodeIndex a) (← nodeIndex b)

def caseName (kind : String) (suffix : List String) : Name :=
  .str `Xxoxxo.Affine.Data (String.intercalate "_" (kind :: suffix))

def declareInferred (name : Name) (proof : Expr) : CommandElabM Unit := do
  let type ← liftTermElabM (Meta.inferType proof)
  declareTheorem name type proof

def valueExpr (w : Expr) : Expr := mkApp (mkConst ``value) w

def repeatWordExpr (background : Expr) (t : Nat) : Expr :=
  mkApp2 (mkConst ``repeatWord) background (mkNatLit t)

def familyExpr (background ends : Expr) (n : Nat) : Expr :=
  mkApp3 (mkConst ``pathFamily) background (mkNatLit n) ends

def pathEndsExpr (background : Expr) (phase : Nat) (left right : String) : CommandElabM Expr := do
  let ident (stone : String) : CommandElabM Ident :=
    match stone with
    | "x" => pure (mkIdent ``Stone.x)
    | "o" => pure (mkIdent ``Stone.o)
    | _ => throwError "expected color x or o"
  let left ← ident left
  let right ← ident right
  let phase := Syntax.mkNumLit (toString phase)
  let term ← `(⟨⟨$phase:num, by decide⟩, $left:ident, $right:ident⟩)
  liftTermElabM do
    let ends ← Term.elabTermEnsuringType term (mkApp (mkConst ``PathEnds) background)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ends

end

end Xxoxxo.Affine
