/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.FiniteReflection
public import Xxoxxo.Certificate.Cases
public import Xxoxxo.Decorated.CappedWords
public meta import Xxoxxo.Affine.FiniteReflection

/-! # Kernel-checked closed instances for the capped Clobber families -/

namespace Xxoxxo.Decorated

open Xxoxxo.Certificate

public section

theorem close_capped_base (t : Nat) (l r : Stone) (a b : Game.{0})
    (h : value (cappedRepeat t l r) = a) (hm : multiples (cappedCoefficient t l r) = b)
    (he : a = b) : value (cappedRepeat t l r) = cappedCoefficient t l r • up :=
  h.trans (he.trans hm.symm)

theorem close_capped_counterexample (t : Nat) (a b s : Game.{0})
    (ha : value (asymmetricCapped t) = a) (hb : value (asymmetricCapped (t + 2)) = b)
    (hs : gameAdd a upNode = s) (hle : GameLE s b) (hne : NoGameLE b s) :
    value (asymmetricCapped t) + up < value (asymmetricCapped (t + 2)) := by
  rw [ha, hb, ← upNode_eq]
  change gameAdd a upNode < b
  rw [hs]
  exact lt_iff_le_not_ge.mpr ⟨hle, hne⟩

end

public meta section

open Lean Elab Command Xxoxxo.Affine

private def dataName (kind : String) (suffix : List String) : Name :=
  .str `Xxoxxo.Decorated.Data (String.intercalate "_" (kind :: suffix))

private def cappedWord (count n phase : Nat) (left right : Expr) : Expr :=
  if count == 1 then
    let b := mkConst (if phase == 0 then ``Bool.false else ``Bool.true)
    mkApp4 (mkConst ``oneCapped) (mkNatLit n) b left right
  else
    mkApp3 (mkConst ``twoCapped) (mkNatLit n) left right

private def capColor (letter : String) : CommandElabM Expr :=
  match letter with
  | "x" => pure (stoneExpr true)
  | "o" => pure (stoneExpr false)
  | _ => throwError "expected cap color x or o"

private def declareShift (offset : Nat) (count n phase left right long short : String) :
    CommandElabM Unit := do
  let c ← readNat count
  let len ← readNat n
  let p ← readNat phase
  let l ← capColor left
  let r ← capColor right
  let a ← certifiedValue (← readNat long)
  let b ← certifiedValue (← readNat short)
  let sum ← certifiedSum b.game (gameNode (offset + 2))
  let proof := mkAppN (mkConst ``certify_shift)
    #[cappedWord c len p l r, cappedWord c (len - 6) p l r, a.game, b.game, sum.game,
      a.proof, b.proof, sum.proof, ← gamesEqual a.game sum.game]
  declareInferred (dataName s!"shift{count}" [n, phase, left, right]) proof

private def declareWitness (offset : Nat) (count n phase left right wit i j : String) :
    CommandElabM Unit := do
  let w := cappedWord (← readNat count) (← readNat n) (← readNat phase)
    (← capColor left) (← capColor right)
  let id ← readNat wit
  let board ← certifiedValue id
  let (hL, L) ← wordOptionsProof id true
  let (hR, R) ← wordOptionsProof id false
  let i' ← readNat i
  let j' ← readNat j
  let (hi, l) ← optionAt L i'
  let (hj, r) ← optionAt R j'
  let two ← certifiedMultiple (offset + 2) 2
  let ls ← certifiedSum l two.game
  let rs ← certifiedSum r (gameNode (offset + 2))
  let gs ← certifiedSum board.game (gameNode (offset + 1))
  let proof := mkAppN (mkConst ``certify_witness)
    #[w, L, R, board.game, l, r, two.game, ls.game, rs.game, gs.game, mkNatLit i',
      mkNatLit j', board.proof, hL, hR, hi, hj, two.proof, ls.proof, rs.proof, gs.proof,
      ← gamesLE board.game ls.game, ← gamesLE rs.game gs.game]
  declareInferred (dataName s!"witness{count}" [n, phase, left, right]) proof

private def declareBase (offset : Nat) (t left right word count : String) : CommandElabM Unit := do
  let a ← certifiedValue (← readNat word)
  let b ← certifiedMultiple (offset + 2) (← readNat count)
  let proof := mkAppN (mkConst ``close_capped_base)
    #[mkNatLit (← readNat t), ← capColor left, ← capColor right, a.game, b.game,
      a.proof, b.proof, ← gamesEqual a.game b.game]
  declareInferred (dataName "base" [t, "0", left, right]) proof

private def declareCounterexample (offset : Nat) (t short long : String) : CommandElabM Unit := do
  let a ← certifiedValue (← readNat short)
  let b ← certifiedValue (← readNat long)
  let sum ← certifiedSum a.game (gameNode (offset + 2))
  let proof := mkAppN (mkConst ``close_capped_counterexample)
    #[mkNatLit (← readNat t), a.game, b.game, sum.game, a.proof, b.proof, sum.proof,
      ← gamesLE sum.game b.game, ← gamesLE b.game sum.game]
  declareInferred (dataName "cutoff" [t]) proof

private def declareDecorated (offset : Nat) (line : String) : CommandElabM Unit := do
  match line.splitOn " " with
  | ["ds", count, n, phase, left, right, long, short] =>
    declareShift offset count n phase left right long short
  | ["dw", count, n, phase, left, right, w, i, j] =>
    declareWitness offset count n phase left right w i j
  | ["db", t, l, r, w, count] => declareBase offset t l r w count
  | ["dc", t, short, long] => declareCounterexample offset t short long
  | _ => throwError "invalid capped Clobber certificate row"

elab "decorated_certificate " offset:num input:str : command =>
  runRows input.getString (declareDecorated offset.getNat)

end

end Xxoxxo.Decorated
