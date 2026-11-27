/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.PathTest
public import Xxoxxo.Affine.Patterns
import Xxoxxo.Affine.Finite
import Xxoxxo.Affine.PathWords

/-! # Periods and bounds for three Clobber backgrounds -/

public section

namespace Xxoxxo.Affine

/-- Adding four stones in phase preserves the value from length six onward. -/
theorem xxoo_endpoint_periodicity (n : ℕ) (e : PathEnds xxoo) (hn : 6 ≤ n) :
    value (pathFamily xxoo (n + 4) e) = value (pathFamily xxoo n e) :=
  path_zero_period_of_checks (T := 6) (d := 4) (by decide) (by decide) (by decide)
    xxoo_zero_checks n e hn

/-- Adding six stones in phase preserves the value from length 43 onward. -/
theorem xxxxoo_endpoint_periodicity (n : ℕ) (e : PathEnds xxxxoo) (hn : 43 ≤ n) :
    value (pathFamily xxxxoo (n + 6) e) = value (pathFamily xxxxoo n e) :=
  path_zero_period_of_checks (T := 43) (d := 6) (by decide) (by decide) (by decide)
    xxxxoo_zero_checks n e hn

/-- The affine seed assignment is a lower bound for every endpoint type of `xxxo`. -/
theorem xxxo_endpoint_lower (n : ℕ) (e : PathEnds xxxo) :
    let w := pathFamily xxxo n e
    pathProposal 49 8 (2 • up + star) w ≤ value w := by
  let D := 2 • up + star
  let K : Cut := ⟨[0], [up]⟩
  refine path_lower_of_checks (T := 49) (d := 8) (k := 1) (D := D) (by decide) (by decide)
    (by decide) K (by decide) ?_ xxxo_initial_checks ?_ n e
  · change gameFromOptions [0] [up] = 1 • D
    rw [← two_up_add_star_presentation, one_nsmul]
  · intro m f hlo hhi
    have h := xxxo_reference_checks m f hlo hhi
    refine ⟨h.1, ?_⟩
    intro a ha
    obtain rfl : a = 0 := by simpa [K] using ha
    change ∃ l ∈ optionValues (pathProposal 49 8 D) (pathFamily xxxo m f) .x,
      pathCut 49 8 D (pathFamily xxxo m f) + 0 ≤ l + gameFromOptions [0] [up]
    simpa only [add_zero, ← two_up_add_star_presentation] using h.2

private theorem xxoo_left_path (t : ℕ) (ht : 1 ≤ t) :
    .o :: repeatWord xxoo t = pathFamily xxoo (4 * t + 1) ⟨0, .o, .o⟩ := by
  cases t with
  | zero => omega
  | succ t =>
    simpa [Nat.add_comm] using
      padded_repeatWord_eq_pathFamily (background := xxoo) (t + 1) [.o] []
        (by decide) (by decide) ⟨0, .o, .o⟩ (by decide) (by simp)
        (by simp only [List.getLast?_append, repeatWord_getLast?_succ]; rfl)

private theorem xxoo_right_path (t : ℕ) (ht : 1 ≤ t) :
    repeatWord xxoo t ++ [.x] = pathFamily xxoo (4 * t + 1) ⟨1, .x, .x⟩ := by
  cases t with
  | zero => omega
  | succ t =>
    simpa using
      padded_repeatWord_eq_pathFamily (background := xxoo) (t + 1) [] [.x]
        (by decide) (by decide) ⟨1, .x, .x⟩ (by decide) (by simp) (by simp)

private theorem xxoo_both_path (t : ℕ) (ht : 1 ≤ t) :
    .o :: (repeatWord xxoo t ++ [.x]) = pathFamily xxoo (4 * t + 2) ⟨0, .o, .x⟩ := by
  cases t with
  | zero => omega
  | succ t =>
    simpa [show 1 + 4 * (t + 1) + 1 = 4 * (t + 1) + 2 by omega] using
      padded_repeatWord_eq_pathFamily (background := xxoo) (t + 1) [.o] [.x]
        (by decide) (by decide) ⟨0, .o, .x⟩ (by decide) (by simp)
        (by simp only [List.getLast?_append]; rfl)

private theorem xxxxoo_left_path (t : ℕ) (ht : 1 ≤ t) :
    .o :: repeatWord xxxxoo t = pathFamily xxxxoo (6 * t + 1) ⟨0, .o, .o⟩ := by
  cases t with
  | zero => omega
  | succ t =>
    simpa [Nat.add_comm] using
      padded_repeatWord_eq_pathFamily (background := xxxxoo) (t + 1) [.o] []
        (by decide) (by decide) ⟨0, .o, .o⟩ (by decide) (by simp)
        (by simp only [List.getLast?_append, repeatWord_getLast?_succ]; rfl)

private theorem xxxo_repeat_path (t : ℕ) (ht : 1 ≤ t) :
    repeatWord xxxo t = pathFamily xxxo (4 * t) ⟨1, .x, .o⟩ := by
  cases t with
  | zero => omega
  | succ t =>
    simpa using
      padded_repeatWord_eq_pathFamily (background := xxxo) (t + 1) [] []
        (by decide) (by decide) ⟨1, .x, .o⟩ (by decide) (by simp) (by simp)

private theorem value_of_periodic_seeds {background : Word} {T d padding lo hi : ℕ}
    (w : ℕ → Word) (e : PathEnds background) (g : Game.{0})
    (hlo : lo ≤ hi) (hstart : T ≤ d * hi + padding)
    (hword : ∀ t, lo ≤ t → w t = pathFamily background (d * t + padding) e)
    (hperiod : ∀ n, T ≤ n →
      value (pathFamily background (n + d) e) = value (pathFamily background n e))
    (hbase : ∀ t, lo ≤ t → t ≤ hi → value (w t) = g) :
    ∀ t, lo ≤ t → value (w t) = g := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases h : t ≤ hi
    · exact hbase t ht h
    have hmul := Nat.mul_le_mul_left d (show hi ≤ t - 1 by omega)
    have hlen : d * (t - 1) + padding + d = d * t + padding := by
      calc
        _ = d * (t - 1 + 1) + padding := by rw [Nat.mul_succ]; ac_rfl
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
    have hstep := hperiod (d * (t - 1) + padding) (by omega)
    rw [hlen, ← hword t ht, ← hword (t - 1) (by omega)] at hstep
    exact hstep.trans (ih (t - 1) (by omega) (by omega))

/-- A white stone followed by positive repetitions of `xxoo` is worth up. -/
theorem xxoo_left_value (t : ℕ) (ht : 1 ≤ t) : value (.o :: repeatWord xxoo t) = up :=
  value_of_periodic_seeds (T := 6) (d := 4) (padding := 1) (lo := 1) (hi := 2)
    (fun s => .o :: repeatWord xxoo s) ⟨0, .o, .o⟩ up (by decide) (by decide)
    xxoo_left_path (fun n => xxoo_endpoint_periodicity n _) xxoo_left_seed_checks t ht

/-- Positive repetitions of `xxoo` followed by a black stone are worth down. -/
theorem xxoo_right_value (t : ℕ) (ht : 1 ≤ t) : value (repeatWord xxoo t ++ [.x]) = -up :=
  value_of_periodic_seeds (T := 6) (d := 4) (padding := 1) (lo := 1) (hi := 2)
    (fun s => repeatWord xxoo s ++ [.x]) ⟨1, .x, .x⟩ (-up) (by decide) (by decide)
    xxoo_right_path (fun n => xxoo_endpoint_periodicity n _) xxoo_right_seed_checks t ht

/-- A white stone, positive repetitions of `xxoo`, and a black stone are worth star. -/
theorem xxoo_both_value (t : ℕ) (ht : 1 ≤ t) :
    value (.o :: (repeatWord xxoo t ++ [.x])) = star :=
  value_of_periodic_seeds (T := 6) (d := 4) (padding := 2) (lo := 1) (hi := 2)
    (fun s => .o :: (repeatWord xxoo s ++ [.x])) ⟨0, .o, .x⟩ star (by decide) (by decide)
    xxoo_both_path (fun n => xxoo_endpoint_periodicity n _) xxoo_both_seed_checks t ht

/-- A white stone followed by at least four copies of `xxxxoo` has a constant value. -/
theorem xxxxoo_left_value (t : ℕ) (ht : 4 ≤ t) :
    value (.o :: repeatWord xxxxoo t) = J (J (J (up + star))) :=
  value_of_periodic_seeds (T := 43) (d := 6) (padding := 1) (lo := 4) (hi := 8)
    (fun s => .o :: repeatWord xxxxoo s) ⟨0, .o, .o⟩ _ (by decide) (by decide)
    (fun s hs => xxxxoo_left_path s (by omega)) (fun n => xxxxoo_endpoint_periodicity n _)
    xxxxoo_left_seed_checks t ht

/-- Adding two blocks adds two ups and a star to the explicit lower bound. -/
theorem xxxoBound_add_two (t : ℕ) (ht : 1 ≤ t) :
    xxxoBound (t + 2) = xxxoBound t + (2 • up + star) := by
  unfold xxxoBound
  have hpar : (t + 2) % 2 = t % 2 := by omega
  have hcoeff : (if (t + 2) % 2 = 1 then t + 2 else t + 2 - 1) =
      (if t % 2 = 1 then t else t - 1) + 2 := by
    rw [hpar]
    split <;> omega
  have hs : (if (t + 2) % 4 = 1 ∨ (t + 2) % 4 = 2 then star else 0) =
      (if t % 4 = 1 ∨ t % 4 = 2 then star else 0) + star := by
    have hcases : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · simp [h, show (t + 2) % 4 = 2 by omega]
    · simp [h, show (t + 2) % 4 = 3 by omega, star_add_star]
    · simp [h, show (t + 2) % 4 = 0 by omega, star_add_star]
    · simp [h, show (t + 2) % 4 = 1 by omega]
  rw [hcoeff, hs, add_nsmul]
  ac_rfl

private theorem xxxoBound_le_proposal (t : ℕ) (ht : 13 ≤ t) :
    xxxoBound t ≤ pathProposal 49 8 (2 • up + star) (repeatWord xxxo t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases hshort : t ≤ 14
    · rw [pathProposal_short (by simp; omega)]
      exact xxxo_whole_checks t (by omega) hshort
    let s := t - 2
    have hs : 13 ≤ s := by dsimp [s]; omega
    have hst : s + 2 = t := by dsimp [s]; omega
    have hstep := pathProposal_step (T := 49) (d := 8) (n := 4 * s)
      (by decide) (by decide) (by omega : 49 ≤ 4 * s)
      (background := xxxo) ⟨1, .x, .o⟩ (2 • up + star)
    rw [show 4 * s + 8 = 4 * t by omega,
      ← xxxo_repeat_path t (by omega), ← xxxo_repeat_path s (by omega)] at hstep
    have hb := xxxoBound_add_two s (by omega)
    rw [hst] at hb
    rw [hstep, hb]
    exact add_le_add_left (ih s (by omega) hs) (2 • up + star)

/-- The explicit affine lower bound holds for every positive repetition of `xxxo`. -/
theorem xxxo_whole_lower (t : ℕ) (ht : 1 ≤ t) :
    xxxoBound t ≤ value (repeatWord xxxo t) := by
  by_cases h : t ≤ 14
  · exact xxxo_whole_checks t ht h
  have hl := xxxo_endpoint_lower (4 * t) ⟨1, .x, .o⟩
  rw [← xxxo_repeat_path t ht] at hl
  exact (xxxoBound_le_proposal t (by omega)).trans hl

end Xxoxxo.Affine

end
