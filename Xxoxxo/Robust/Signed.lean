/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ShortTranslation
public import Xxoxxo.Game.Short
public import Xxoxxo.Game.Negation
public import Xxoxxo.Robust.SemilinearDecision
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Translated cuts with signed stocks of up

After the torsion contribution is fixed, all multiplicities enter through
one integer. Positive and negative tails stabilize separately. Negation
exchanges the two move lists and the players' winning flags.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated

/-- Shift the options and the anchor together, and inspect Left's flag for the given turn. -/
def shiftFlag (Q : Cut) (a d : Game.{0}) (p : Player) : Bool :=
  leftFlag p ((Q.translate d).value - (a + d))

private def shiftForms (L : List ShortForm) (η : ShortValue) : List ShortForm :=
  L.map fun f ↦ (f.toShortValue + η).presentation

private theorem shortCut_shift (L R : List ShortForm) (η : ShortValue) :
    shortCut (shiftForms L η) (shiftForms R η) = (shortCut L R).translate η.val := by
  simp only [shortCut, shiftForms, Cut.translate, List.map_map, Function.comp_def,
    ShortValue.presentation_value]
  rfl

private theorem flags_positive_tail (L R : List ShortForm) (A : ShortForm) (η : ShortValue) :
    ∃ c : ℕ, ∀ n ≥ c, ∀ p,
      shiftFlag (shortCut L R) A.value (n • up + η.val) p =
        shiftFlag (shortCut L R) A.value (c • up + η.val) p := by
  obtain ⟨c, hc⟩ := short_up_translation_stable (A.toShortValue + η).presentation
    (shiftForms L η) (shiftForms R η)
  refine ⟨c, fun n hn p ↦ ?_⟩
  have h := hc n hn p
  rw [shortCut_shift, ShortValue.presentation_value, Cut.translate_add, Cut.translate_add] at h
  simpa only [shiftFlag, AddSubgroup.coe_add, ShortForm.toShortValue, add_assoc, add_left_comm,
    add_comm] using h

private def conjugate (Q : Cut) : Cut := ⟨Q.right.map (-·), Q.left.map (-·)⟩

private theorem conjugate_value (Q : Cut) : (conjugate Q).value = -Q.value :=
  (neg_gameFromOptions Q.left Q.right).symm

private theorem conjugate_translate (Q : Cut) (d : Game.{0}) :
    conjugate (Q.translate d) = (conjugate Q).translate (-d) := by
  simp only [conjugate, Cut.translate, List.map_map, Function.comp_def, neg_add_rev, add_comm]

private theorem shortCut_neg (L R : List ShortForm) :
    shortCut (R.map ShortForm.neg) (L.map ShortForm.neg) = conjugate (shortCut L R) := by
  simp [shortCut, conjugate, List.map_map, Function.comp_def]

private theorem leftFlag_neg (p : Player) (g : Game.{0}) :
    leftFlag p (-g) = !(leftFlag (-p) g) := by
  cases p <;> apply Bool.eq_iff_iff.mpr <;> simp [← Bool.not_eq_true, Wins]

private theorem shiftFlag_conjugate (Q : Cut) (a d : Game.{0}) (p : Player) :
    shiftFlag (conjugate Q) (-a) (-d) p = !(shiftFlag Q a d (-p)) := by
  rw [shiftFlag, ← conjugate_translate, conjugate_value]
  rw [show -(Q.translate d).value - (-a + -d) = -((Q.translate d).value - (a + d)) by abel]
  exact leftFlag_neg p _

private theorem flags_negative_tail (L R : List ShortForm) (A : ShortForm) (η : ShortValue) :
    ∃ c : ℕ, ∀ n ≥ c, ∀ p,
      shiftFlag (shortCut L R) A.value (-(n • up) + η.val) p =
        shiftFlag (shortCut L R) A.value (-(c • up) + η.val) p := by
  obtain ⟨c, hc⟩ := flags_positive_tail (R.map ShortForm.neg) (L.map ShortForm.neg) A.neg (-η)
  refine ⟨c, fun n hn p ↦ ?_⟩
  have h := hc n hn (-p)
  rw [shortCut_neg, ShortForm.value_neg] at h
  have flip (m : ℕ) : m • up + (-η).val = -(-(m • up) + η.val) := by
    change m • up + -η.val = _
    abel
  have he := congrArg Bool.not h
  simpa only [flip, shiftFlag_conjugate, neg_neg, Bool.not_not] using he

/-- Truncating the signed coefficient to a symmetric finite interval suffices for
every probe and every torsion class in a prescribed finite family. -/
theorem signed_flags_clip {Γ : Type*} [Finite Γ] (L R : List ShortForm) (A : ShortForm)
    (η : Γ → ShortValue) :
    ∃ b : ℕ, ∀ (e : Γ) (z : ℤ) (p : Player),
      shiftFlag (shortCut L R) A.value (z • up + (η e).val) p =
        shiftFlag (shortCut L R) A.value ((max (-(b : ℤ)) (min b z)) • up + (η e).val) p := by
  classical
  let := Fintype.ofFinite Γ
  choose c hc using fun e ↦ flags_positive_tail L R A (η e)
  choose k hk using fun e ↦ flags_negative_tail L R A (η e)
  let b := Finset.univ.sup (fun e ↦ max (c e) (k e))
  have bound (e : Γ) : max (c e) (k e) ≤ b :=
    Finset.le_sup (f := fun e ↦ max (c e) (k e)) (Finset.mem_univ e)
  refine ⟨b, fun e z p ↦ ?_⟩
  by_cases hpos : (b : ℤ) ≤ z
  · rw [min_eq_left hpos, max_eq_right (by omega)]
    have h₁ := hc e z.toNat (by have := bound e; omega) p
    have h₂ := hc e b (by have := bound e; omega) p
    rw [← Int.toNat_of_nonneg (show 0 ≤ z by omega)]
    simpa only [natCast_zsmul] using h₁.trans h₂.symm
  · rw [min_eq_right (by omega)]
    by_cases hneg : z ≤ -(b : ℤ)
    · rw [max_eq_left hneg]
      have h₁ := hk e (-z).toNat (by have := bound e; omega) p
      have h₂ := hk e b (by have := bound e; omega) p
      have hz : z = -(((-z).toNat : ℕ) : ℤ) := by omega
      conv_lhs => rw [hz]
      simpa only [neg_zsmul, natCast_zsmul] using h₁.trans h₂.symm
    · rw [max_eq_right (by omega)]

/-- A two-torsion component depends only on the parity of its multiplicity. -/
theorem nsmul_of_two_torsion (t : Game.{0}) (ht : t + t = 0) (n : ℕ) :
    n • t = if n % 2 = 1 then t else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases h : n % 2 = 1 <;> simp [h, show (n+1) % 2 = 1 ↔ ¬n % 2 = 1 by omega, ht]

/-- A finite nim heap as an element of the subgroup of short Conway games. -/
def shortNimber (m : ℕ) : ShortValue :=
  ShortForm.toShortValue ⟨IGame.nim (Nimber.of m), by
    rw [IGame.short_iff_birthday_finite, IGame.birthday_nim]
    exact NatOrdinal.natCast_lt_omega0 m⟩

@[simp] theorem shortNimber_val (m : ℕ) : (shortNimber m).val = nimValue m := rfl

@[simp] theorem shortNimber_add_self (m : ℕ) : shortNimber m + shortNimber m = 0 := by
  apply Subtype.ext
  change nimValue m + nimValue m = 0
  rw [← nimValue_xor]
  simp

/-- Summing signed stocks produces one integer weight and one parity-dependent game. -/
theorem sum_signed_increments {I : Type*} [Fintype I] (w : I → ℤ) (t : I → Game.{0})
    (ht : ∀ i, t i + t i = 0) (m : I → ℕ) :
    (∑ i, m i • (w i • up + t i)) = signedWeight w m • up +
      ∑ i, if m i % 2 = 1 then t i else 0 := by
  classical
  simp only [nsmul_add, Finset.sum_add_distrib, nsmul_of_two_torsion _ (ht _) _, signedWeight]
  congr 1
  suffices h : ∀ s : Finset I, (∑ i ∈ s, m i • w i • up) = (∑ i ∈ s, (m i : ℤ) * w i) • up from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, add_zsmul, mul_zsmul,
      natCast_zsmul]

/-- A choice of accepting flags covers the lower comparison, its reverse, and equality.
The finite semilinear test then decides this choice over every admissible stock. -/
theorem signed_semilinear_comparison {I : Type*} [Fintype I] (w : I → ℤ) (t : I → ShortValue)
    (ht : ∀ i, t i + t i = 0) (L R : List ShortForm) (A : ShortForm)
    (accept : (Player → Bool) → Bool) :
    ∃ b : ℕ, ∀ pieces : List (SemilinearPiece I),
      testSignedSemilinear w b (fun z parity ↦ accept (fun p ↦ shiftFlag (shortCut L R) A.value
        (z • up + ∑ i, if parity i then (t i).val else 0) p)) pieces = true ↔
      ∀ m : I → ℕ, (∃ piece ∈ pieces, piece.Contains m) →
        accept (fun p ↦ shiftFlag (shortCut L R) A.value (∑ i, m i • (w i • up + (t i).val)) p) =
          true := by
  classical
  let η (parity : I → Bool) : ShortValue := ∑ i, if parity i then t i else 0
  have hep (e : I → Bool) : (η e).val = ∑ i, if e i then (t i).val else 0 := by
    change shortValues.subtype (∑ i, if e i then t i else 0) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases e i <;> simp
  obtain ⟨b, hb⟩ := signed_flags_clip L R A η
  refine ⟨b, fun pieces ↦ ?_⟩
  rw [testSignedSemilinear_iff]
  have he (m : I → ℕ) : (fun p ↦ shiftFlag (shortCut L R) A.value
      (∑ i, m i • (w i • up + (t i).val)) p) =
      fun p ↦ shiftFlag (shortCut L R) A.value ((clipSigned b (signedWeight w m)) • up +
        ∑ i, if countParity m i then (t i).val else 0) p := by
    funext p
    rw [sum_signed_increments _ _ (fun i ↦ congrArg Subtype.val (ht i))]
    simpa only [hep, countParity, Bool.decide_coe, decide_eq_true_eq, clipSigned] using
      hb (countParity m) (signedWeight w m) p
  simp only [he]

/-- Signed stocks with a finite nim heap attached to each increment admit a universal
comparison test on any finite union of linear sets of multiplicities. -/
theorem signed_nimber_semilinear_comparison {I : Type*} [Fintype I] (w : I → ℤ) (heap : I → ℕ)
    (L R : List ShortForm) (A : ShortForm) (accept : (Player → Bool) → Bool) :
    ∃ b : ℕ, ∀ pieces : List (SemilinearPiece I),
      testSignedSemilinear w b (fun z parity ↦ accept (fun p ↦ shiftFlag (shortCut L R) A.value
        (z • up + ∑ i, if parity i then nimValue (heap i) else 0) p)) pieces = true ↔
      ∀ m : I → ℕ, (∃ piece ∈ pieces, piece.Contains m) →
        accept (fun p ↦ shiftFlag (shortCut L R) A.value
          (∑ i, m i • (w i • up + nimValue (heap i))) p) = true :=
  signed_semilinear_comparison w (fun i ↦ shortNimber (heap i))
    (fun i ↦ shortNimber_add_self (heap i)) L R A accept

end Xxoxxo.Robust
end
