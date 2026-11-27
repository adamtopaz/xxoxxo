/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board
public import Xxoxxo.Certificate.Kernel
public meta import Xxoxxo.Certificate.BoardReflection

/-!
# The bounded Clobber cases

These rules transfer the comparisons and sums in the certificate to equations and witness
inequalities for the actual boards. The generated conclusions use the endpoint family and
the repeated `xxo` word directly.
-/

public section

namespace Xxoxxo.Certificate

abbrev ShiftCase (long short : Word) : Prop := value long = value short + up

abbrev WitnessCase (w : Word) : Prop :=
  (∃ l ∈ optionValues value w .x, value w ≤ l + 2 • up) ∧
  (∃ r ∈ optionValues value w .o, r + up ≤ value w + star)

abbrev MainCase (t : Nat) : Prop := value (repeatXXO t) = ((t + 1) / 2) • up

theorem certify_shift (long short : Word) (a b c : Game.{0})
    (hLong : value long = a) (hShort : value short = b)
    (sum : gameAdd b upNode = c) (same : a = c) : ShiftCase long short := by
  change value long = value short + up
  rw [hLong, hShort, ← upNode_eq]
  change a = gameAdd b upNode
  rwa [sum]

theorem certify_witness (w : Word) (left right : List Game.{0})
    (g l r twice lSum rSum gSum : Game.{0}) (i j : Nat)
    (boardValue : value w = g) (leftOptions : optionValues value w .x = left)
    (rightOptions : optionValues value w .o = right)
    (leftIndex : left[i]? = some l) (rightIndex : right[j]? = some r)
    (two : multiples 2 = twice)
    (leftSum : gameAdd l twice = lSum) (rightSum : gameAdd r upNode = rSum)
    (starSum : gameAdd g starNode = gSum) (leftComparison : GameLE g lSum)
    (rightComparison : GameLE rSum gSum) : WitnessCase w := by
  change (∃ l ∈ optionValues value w .x, value w ≤ l + 2 • up) ∧
    (∃ r ∈ optionValues value w .o, r + up ≤ value w + star)
  rw [boardValue, leftOptions, rightOptions]
  refine ⟨⟨l, List.mem_of_getElem? leftIndex, ?_⟩, ⟨r, List.mem_of_getElem? rightIndex, ?_⟩⟩
  · change g ≤ gameAdd l (multiples 2)
    rwa [two, leftSum]
  · rw [← upNode_eq, ← starNode_eq]
    change gameAdd r upNode ≤ gameAdd g starNode
    rwa [rightSum, starSum]

theorem certify_main (t : Nat) (a b : Game.{0}) (boardValue : value (repeatXXO t) = a)
    (count : multiples ((t + 1) / 2) = b) (same : a = b) : MainCase t :=
  boardValue.trans (same.trans count.symm)

@[expose] def phaseZero : Fin 3 := 0
@[expose] def phaseOne : Fin 3 := 1
@[expose] def phaseTwo : Fin 3 := 2

end Xxoxxo.Certificate

end

public meta section

namespace Xxoxxo.Certificate

open Lean Elab Command

private def multipleName (n : Nat) : Name := .num `Xxoxxo.Certificate.multiple n

private def multipleProof (n : Nat) : CommandElabM (Expr × Expr) := do
  if n == 0 then return (mkConst ``multiple_zero, mkConst ``zeroNode)
  let name := multipleName n
  let some info := (← getEnv).find? name
    | throwError "missing certificate for {n} copies of up"
  let #[_, _, result] := info.type.getAppArgs
    | throwError "invalid certificate for {n} copies of up"
  return (mkConst name, result)

private def declareMultiple (n : Nat) : CommandElabM Unit := do
  if n == 0 then throwError "multiplicity zero is already certified"
  let (prev, a) ← multipleProof (n - 1)
  let (sum, b) ← sumProof (← nodeIndex a) 2
  let proof := mkApp5 (mkConst ``multiple_succ) (mkNatLit (n - 1)) a b prev sum
  declareTheorem (multipleName n)
    (equality gameType gameLevel (mkApp (mkConst ``multiples) (mkNatLit n)) b) proof

private def endsExpr (phase left right : String) : CommandElabM Expr := do
  let phase ← match phase with
    | "0" => pure ``phaseZero
    | "1" => pure ``phaseOne
    | "2" => pure ``phaseTwo
    | _ => throwError "phase must be 0, 1 or 2"
  let stone (letter : String) := match letter with
    | "x" => pure ``Stone.x
    | "o" => pure ``Stone.o
    | _ => throwError "stone must be x or o"
  return mkApp3 (mkConst ``Ends.mk) (mkConst phase)
    (mkConst (← stone left)) (mkConst (← stone right))

private def caseName (kind : String) (suffix : List String) : Name :=
  .str `Xxoxxo.Certificate (String.intercalate "_" (kind :: suffix))

private def familyExpr (n : Nat) (ends : Expr) : Expr :=
  mkApp2 (mkConst ``family) (mkNatLit n) ends

private def declareShift (n : Nat) (ends : Expr) (name : Name) (long short : Nat) :
    CommandElabM Unit := do
  let (hLong, a) ← wordValueProof long
  let (hShort, b) ← wordValueProof short
  let (sum, c) ← sumProof (← nodeIndex b) 2
  let same := nodeEquality (← nodeIndex a) (← nodeIndex c)
  let proof := mkAppN (mkConst ``certify_shift)
    #[wordNode long, wordNode short, a, b, c, hLong, hShort, sum, same]
  declareTheorem name
    (mkApp2 (mkConst ``ShiftCase) (familyExpr n ends) (familyExpr (n - 6) ends)) proof

private def declareWitness (n : Nat) (ends : Expr) (name : Name) (word i j : Nat) :
    CommandElabM Unit := do
  let (hWord, g) ← wordValueProof word
  let (hLeft, left) ← wordOptionsProof word true
  let (hRight, right) ← wordOptionsProof word false
  let (hi, l) ← optionAt left i
  let (hj, r) ← optionAt right j
  let (two, twice) ← multipleProof 2
  let (leftSum, lSum) ← sumProof (← nodeIndex l) (← nodeIndex twice)
  let (rightSum, rSum) ← sumProof (← nodeIndex r) 2
  let (starSum, gSum) ← sumProof (← nodeIndex g) 1
  let leftComparison := comparison (← nodeIndex g) (← nodeIndex lSum)
  let rightComparison := comparison (← nodeIndex rSum) (← nodeIndex gSum)
  let proof := mkAppN (mkConst ``certify_witness)
    #[wordNode word, left, right, g, l, r, twice, lSum, rSum, gSum, mkNatLit i, mkNatLit j,
      hWord, hLeft, hRight, hi, hj, two, leftSum, rightSum, starSum,
      leftComparison, rightComparison]
  declareTheorem name (mkApp (mkConst ``WitnessCase) (familyExpr n ends)) proof

private def declareMain (t word : Nat) : CommandElabM Unit := do
  let (hWord, a) ← wordValueProof word
  let (count, b) ← multipleProof ((t + 1) / 2)
  let same := nodeEquality (← nodeIndex a) (← nodeIndex b)
  let proof := mkApp6 (mkConst ``certify_main) (mkNatLit t) a b hWord count same
  declareTheorem (caseName "main" [toString t]) (mkApp (mkConst ``MainCase) (mkNatLit t)) proof

private def declareCase (line : String) : CommandElabM Unit := do
  match line.splitOn " " with
  | ["m", n] => declareMultiple (← readNat n)
  | ["s", n, s, l, r, long, short] =>
    declareShift (← readNat n) (← endsExpr s l r) (caseName "shift" [n, s, l, r])
      (← readNat long) (← readNat short)
  | ["w", n, s, l, r, word, i, j] =>
    declareWitness (← readNat n) (← endsExpr s l r) (caseName "witness" [n, s, l, r])
      (← readNat word) (← readNat i) (← readNat j)
  | ["b", t, word] => declareMain (← readNat t) (← readNat word)
  | _ => throwError "invalid shift, witness, main or multiple row"

elab "game_certificate_cases " input:str : command => runRows input.getString declareCase

end Xxoxxo.Certificate
