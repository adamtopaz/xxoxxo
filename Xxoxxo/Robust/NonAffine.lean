/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.TwoArms
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-! # An ordinary path family with no affine tail

At either parity the values have strictly decreasing first differences.
Summing a fixed positive number of differences preserves strict decrease.
Composing a hypothetical shift with itself lets us stay on one parity.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Affine

/-- The even - indexed paths have a star in the shorter Right option. -/
theorem oneWhite_even_arms (k : ℕ) :
    Xxoxxo.value (oneWhite (2 * k + 2) (2 * k + 3)) = (armCut (2 * k) true).value := by
  rw [oneWhite_value (2 * k + 1) (2 * k + 2), (oneWhite_end k).1, (oneWhite_end k).2]
  simp [armCut, Cut.value]

/-- The odd - indexed paths have a star in the longer Right option. -/
theorem oneWhite_odd_arms (k : ℕ) :
    Xxoxxo.value (oneWhite (2 * k + 3) (2 * k + 4)) = (armCut (2 * k + 1) false).value := by
  rw [oneWhite_value (2 * k + 2) (2 * k + 3), (oneWhite_end k).2]
  rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, (oneWhite_end (k + 1)).1]
  simp [armCut, Cut.value, Nat.mul_add]

/-- Strict midpoint concavity makes every fixed positive - length difference
strictly decrease as its left endpoint advances. -/
theorem arm_span_decreases (e : Bool) (m d : ℕ) (hm : 5 ≤ m) :
    (armCut (m + 1 + (d + 1)) e).value - (armCut (m + 1) e).value <
      (armCut (m + (d + 1)) e).value - (armCut m e).value := by
  let f (n : ℕ) := (armCut n e).value
  have step (n : ℕ) (hn : 5 ≤ n) : f (n + 2) - f (n + 1) < f (n + 1) - f n := by
    rw [sub_lt_sub_iff]
    simpa only [f, add_comm] using armCut_strict_midpoint n hn e
  change f _ - f _ < f _ - f _
  induction d with
  | zero => exact step m hm
  | succ d ih =>
    have h := add_lt_add ih (step (m + (d + 1)) (by omega))
    convert h using 1 <;> simp only [show m + 1 + (d + 1) = m + (d + 1) + 1 by omega,
      show m + 1 + (d + 1 + 1) = m + (d + 1) + 2 by omega,
      show m + (d + 1 + 1) = m + (d + 1) + 1 by omega] <;> abel

/-- No increment, even an arbitrary Conway game, gives a positive additive period
on a tail of the ordinary paths with black arms of lengths n and n + 1. -/
theorem oneWhite_no_affine_tail (d : ℕ) (hd : 0 < d) (D : Game.{0}) (N : ℕ) :
    ¬∀ n ≥ N, Xxoxxo.value (oneWhite (n + d) (n + d + 1)) =
      Xxoxxo.value (oneWhite n (n + 1)) + D := by
  intro h
  let f (n : ℕ) := (armCut n true).value
  let k := N + 5
  have span (j : ℕ) (hj : k ≤ j) : f (2 * j + 2 * d) - f (2 * j) = D + D := by
    have h₁ := h (2 * j + 2) (by dsimp [k] at hj; omega)
    have h₂ := h (2 * j + 2 + d) (by dsimp [k] at hj; omega)
    rw [h₁] at h₂
    rw [show 2 * j + 2 + d + d = 2 * (j + d) + 2 by omega, oneWhite_even_arms (j + d),
      oneWhite_even_arms j] at h₂
    change (armCut (2 * j + 2 * d) true).value - _ = _
    rw [← Nat.mul_add, h₂]
    change _ - (armCut (2 * j) true).value = _
    abel
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * d ≠ 0)
  have h₁ := arm_span_decreases true (2 * k) c (by dsimp [k]; omega)
  have h₂ := arm_span_decreases true (2 * k + 1) c (by dsimp [k]; omega)
  have hh := h₂.trans h₁
  change 2 * d = c + 1 at hc
  rw [← hc, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hh
  change f (2 * (k + 1) + 2 * d) - f (2 * (k + 1)) < f (2 * k + 2 * d) - f (2 * k) at hh
  rw [span _ (by omega), span _ le_rfl] at hh
  exact (lt_irrefl _ hh)

end Xxoxxo.Robust
end
