/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Stability
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-! # Bounded residuals control deletion of a stone -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

theorem Within.symm {k : ℕ} {g h : Game.{0}} (hh : Within k g h) : Within k h g :=
  ⟨sub_le_iff_le_add.mpr hh.2, sub_le_iff_le_add.mp hh.1⟩

/-- Removing one vertex and separately flooring the lengths of the two fragments
loses either zero or one full period. -/
theorem floor_length_split (d l r : ℕ) (hd : 0 < d) :
    (l + 1 + r) / d = l / d + r / d ∨
      (l + 1 + r) / d = l / d + r / d + 1 := by
  have he : l + 1 + r = l % d + r % d + 1 + d * (l / d + r / d) := by
    rw [Nat.mul_add]
    have hl := Nat.div_add_mod l d
    have hr := Nat.div_add_mod r d
    omega
  rw [he, Nat.add_mul_div_left _ _ hd]
  have hl := Nat.mod_lt l hd
  have hr := Nat.mod_lt r hd
  have hm : (l % d + r % d + 1) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  generalize (l % d + r % d + 1) / d = k at hm ⊢
  omega

/-- A bounded affine residual on the original path and its two fragments
bounds the value change independently of their lengths. -/
theorem split_within_of_residual {d M c l r : ℕ} (hd : 0 < d) {D g g₁ g₂ : Game.{0}}
    (hD : Within c 0 D)
    (hg : Within M (((l + 1 + r) / d) • D) g)
    (h₁ : Within M ((l / d) • D) g₁) (h₂ : Within M ((r / d) • D) g₂) :
    Within (3 * M + c) g (g₁ + g₂) := by
  have hsplit : Within c (((l + 1 + r) / d) • D) ((l / d) • D + (r / d) • D) := by
    rcases floor_length_split d l r hd with h | h
    · rw [h, add_nsmul]
      exact (Within.refl _).mono (Nat.zero_le _)
    · rw [h, add_nsmul _ _ 1, add_nsmul _ (l / d) (r / d), one_nsmul]
      simpa only [zero_add, add_zero, Nat.zero_add] using
        (Within.refl ((l / d) • D + (r / d) • D)).add hD.symm
  have h := hg.symm.trans (hsplit.trans (h₁.add h₂))
  simpa only [show M + (c + (M + M)) = 3 * M + c by omega] using h

end Xxoxxo.Robust
end
