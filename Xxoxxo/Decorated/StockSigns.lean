/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Patterns
public import Xxoxxo.Affine.Cut
import Xxoxxo.Decorated.AnchorChecks
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.NormNum

/-!
# Outcomes in the bounded-strategy example

Every residual comparison asks where an integer multiple of up lies relative to zero, star,
the anchor, or the anchor plus star. Each comparison is monotone in that integer.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated

open Affine

/-- The anchor in the example where both bounded strategies succeed at increment up. -/
def stockAnchor : Game.{0} := gameFromOptions [2 • up + star] [star, up]

theorem neg_star : -star = star := by
  rw [star, ← Game.mk_neg, IGame.neg_star]

private theorem add_star_le (a b : Game.{0}) : a + star ≤ b ↔ a ≤ b + star := by
  calc
    _ ↔ (a + star) + star ≤ b + star := (add_le_add_iff_right star).symm
    _ ↔ _ := by rw [add_assoc, star_add_star, add_zero]

private theorem le_add_star (a b : Game.{0}) : a ≤ b + star ↔ a + star ≤ b := (add_star_le a b).symm

/-- The possible right-hand sides of the residual comparison with an integer multiple of up. -/
def barrier (anchor bit : Bool) : Game.{0} :=
  (if anchor then stockAnchor else 0) + if bit then star else 0

/-- Least integer multiple of up above each barrier. -/
def above : Bool → Bool → ℤ
  | false, false => 0
  | false, true => 2
  | true, false => 1
  | true, true => 3

/-- Greatest integer multiple of up below each barrier. -/
def below : Bool → Bool → ℤ
  | false, false | true, false => 0
  | false, true => -2
  | true, true => -1

private theorem up_pos' : (0 : Game.{0}) < up := IGame.up_pos

private theorem star_lt_two_up : star < 2 • up := by
  rw [two_nsmul, star, up, ← Game.mk_add, Game.mk_lt_mk]
  exact IGame.star_lt_up_add_up

private theorem star_not_le_up : ¬ star ≤ up := IGame.star_fuzzy_up.not_le

private theorem up_not_le_star : ¬ up ≤ star := IGame.up_fuzzy_star.not_le

private theorem boundaries (a e : Bool) :
    barrier a e ≤ above a e • up ∧ ¬ barrier a e ≤ (above a e - 1) • up ∧
      below a e • up ≤ barrier a e ∧ ¬ (below a e + 1) • up ≤ barrier a e := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := stock_anchor_checks
  change 0 ≤ stockAnchor at h₀
  change ¬ stockAnchor ≤ 0 at h₁
  change stockAnchor ≤ up at h₂
  change ¬ up ≤ stockAnchor at h₃
  change stockAnchor ≤ 3 • up + star at h₄
  change ¬ stockAnchor ≤ 2 • up + star at h₅
  change star ≤ stockAnchor + up at h₆
  change ¬ star ≤ stockAnchor at h₇
  cases a <;> cases e <;> norm_num [barrier, above, below, Int.reduceNeg, neg_zsmul]
  · exact up_pos'.not_ge
  · exact ⟨star_lt_two_up.le, star_not_le_up,
      (by simpa only [neg_star, two_zsmul, two_nsmul] using neg_le_neg star_lt_two_up.le),
      fun h ↦ star_not_le_up (by simpa only [neg_star, neg_neg] using neg_le_neg h)⟩
  · exact ⟨h₂, h₁, h₀, h₃⟩
  · refine ⟨(add_star_le ..).mpr h₄, fun h ↦ h₅ ((add_star_le ..).mp h), ?_, ?_⟩
    · apply (le_add_star ..).mpr
      simpa only [neg_add_eq_sub, add_comm (-up) star, ← sub_eq_add_neg] using
        (sub_le_iff_le_add.mpr h₆)
    · simpa only [← add_star_le, zero_add] using h₇

/-- Both outcomes for all residual integer coefficients follow from the adjacent cutoff tests. -/
theorem barrier_comparisons (a e : Bool) (z : ℤ) :
    (barrier a e ≤ z • up ↔ above a e ≤ z) ∧
      (z • up ≤ barrier a e ↔ z ≤ below a e) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := boundaries a e
  have mono : Monotone (fun k : ℤ ↦ k • up) := fun _ _ h ↦ zsmul_le_zsmul_left up_pos'.le h
  constructor <;> constructor
  · intro h
    by_contra!
      hlt
    exact h₂ (h.trans (mono (by omega)))
  · exact fun h ↦ h₁.trans (mono h)
  · intro h
    by_contra!
      hlt
    exact h₄ ((mono (by omega)).trans h)
  · exact fun h ↦ (mono h).trans h₃

/-- Neither Right option of the anchor is a direct witness at increment up. -/
theorem stock_no_direct_right_witness :
    ¬ (Affine.Cut.mk [2 • up + star] [star, up]).UpperWitness ⟨[0], [star]⟩ := by
  intro h
  obtain ⟨r, hr, hle⟩ := h star (by simp)
  change r + gameFromOptions [0] [star] ≤ stockAnchor + star at hle
  rw [← up_eq_gameFromOptions] at hle
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have h' := (le_add_star ..).mp hle
    rw [add_comm star up, add_assoc, star_add_star, add_zero] at h'
    exact (stock_anchor_checks.2.2.2.1) h'
  · have h' : (2 : ℤ) • up ≤ barrier true true := by
      simpa [barrier, two_zsmul, stockAnchor] using hle
    have := (barrier_comparisons true true 2).2.mp h'
    exact (by decide : ¬ (2 : ℤ) ≤ below true true) this

end Xxoxxo.Decorated
end
