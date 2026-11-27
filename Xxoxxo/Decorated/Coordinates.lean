/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Cut
public import Xxoxxo.Affine.Multiplicity
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Abel

/-!
# Independent coordinate windows

A coordinate can be advanced while all the others retain their current lengths. Thus the
increments accumulate in any order. Reducing each coordinate separately gives a reference
in a finite box, including coordinates below their resizing threshold.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated

open Affine

/-- Independent thresholds, positive widths, and game increments. A step applies uniformly
in all the other coordinates. -/
structure CoordinateWindow (I : Type*) [DecidableEq I]
    (C : (I → ℕ) → Game.{0}) (Q : (I → ℕ) → Cut) where
  threshold : I → ℕ
  width : I → ℕ
  positive : ∀ i, 0 < width i
  step : I → Game.{0}
  label_step : ∀ x i, threshold i ≤ x i →
    C (Function.update x i (x i + width i)) = C x + step i
  option_step : ∀ x i, threshold i ≤ x i →
    (Q (Function.update x i (x i + width i))).SameOptions ((Q x).translate (step i))

namespace CoordinateWindow

variable {I : Type*} [DecidableEq I] {C : (I → ℕ) → Game.{0}} {Q : (I → ℕ) → Cut}
variable (W : CoordinateWindow I C Q)

/-- The representative in the first window, retaining every short coordinate verbatim. -/
def reference (x : I → ℕ) (i : I) : Fin (W.threshold i + W.width i) :=
  ⟨if x i < W.threshold i then x i else W.threshold i + (x i - W.threshold i) % W.width i, by
    have := Nat.mod_lt (x i - W.threshold i) (W.positive i)
    split <;> omega⟩

/-- How many copies of the increment for a coordinate were removed on reaching the box. -/
def multiplicity (x : I → ℕ) (i : I) : ℕ := (x i - W.threshold i) / W.width i

private def advance (b : I → ℕ) (ks : List I) (i : I) : ℕ := b i + W.width i * ks.count i

private theorem advance_cons (b : I → ℕ) (ks : List I) (i : I) :
    W.advance b (i :: ks) =
      Function.update (W.advance b ks) i (W.advance b ks i + W.width i) := by
  ext j
  by_cases hij : j = i
  · subst j
    simp [advance, Nat.mul_succ, Nat.add_assoc]
  · simp [advance, hij, Ne.symm hij]

private theorem translate_list (b : I → ℕ) (ks : List I)
    (ready : ∀ i ∈ ks, W.threshold i ≤ b i) :
    C (W.advance b ks) = C b + (ks.map W.step).sum ∧
      (Q (W.advance b ks)).SameOptions ((Q b).translate ((ks.map W.step).sum)) := by
  induction ks with
  | nil =>
    have h : W.advance b [] = b := by ext i; simp [advance]
    simp [h, Cut.SameOptions.refl]
  | cons i ks ih =>
    obtain ⟨hC, hQ⟩ := ih (fun j hj ↦ ready j (List.mem_cons_of_mem _ hj))
    have hi : W.threshold i ≤ W.advance b ks i :=
      (ready i (List.mem_cons_self ..)).trans (Nat.le_add_right ..)
    rw [W.advance_cons, W.label_step _ _ hi, hC]
    constructor
    · simp [add_comm, add_assoc]
    · have h := (W.option_step _ _ hi).trans (hQ.translate (W.step i))
      simpa only [Cut.translate_add, List.map_cons, List.sum_cons, add_comm (W.step i)] using h

/-- Both the proposed label and its option sets translate by the sum of independent stocks.
The reference type is a finite product of finite intervals. -/
theorem compress [Fintype I] (x : I → ℕ) :
    let b := fun i ↦ (W.reference x i).val
    let ks := copies Finset.univ.toList (W.multiplicity x)
    let S := (ks.map W.step).sum
    C x = C b + S ∧ (Q x).SameOptions ((Q b).translate S) := by
  let b := fun i ↦ (W.reference x i).val
  let ks := copies Finset.univ.toList (W.multiplicity x)
  have he : W.advance b ks = x := by
    ext i
    have hi : (Finset.univ.toList : List I).count i = 1 :=
      List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)
    simp only [advance, b, reference, ks, count_copies, hi, one_mul, multiplicity]
    by_cases h : x i < W.threshold i
    · simp [h, Nat.sub_eq_zero_of_le h.le]
    · simp only [h, ite_false, Nat.add_assoc, Nat.mod_add_div]
      omega
  have h := W.translate_list b ks (by
    intro i hi
    have h := (mem_copies.mp hi).2
    change 0 < (x i - W.threshold i) / W.width i at h
    change W.threshold i ≤ if x i < W.threshold i then x i else _
    split
    · rename_i hlt
      simp [Nat.sub_eq_zero_of_le hlt.le] at h
    · omega)
  rwa [he] at h

end CoordinateWindow
end Xxoxxo.Decorated
end
