/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game.Up
import Xxoxxo.Affine.Patterns
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Abel

/-!
# One-option presentations for all multiples of up

In the raw sum of copies of up, all moves by the same player agree. The Left move
can be bypassed to obtain a shorter presentation. With one extra star the shorter
presentation has the same pattern with the two star parities interchanged.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Affine

/-- The single-option cut with a Left move to zero. -/
@[expose] def upCutTo (r : Game.{0}) : Cut := ⟨[0], [r]⟩

private theorem cutTo_mono {r r' : Game.{0}} (h : r ≤ r') :
    (upCutTo r).value ≤ (upCutTo r').value := by
  apply gameFromOptions_le_of_domination
  · simp [upCutTo]
  · simpa [upCutTo] using h

private theorem left_stock_star_lt (k : ℕ) (l : Game.{0})
    (hl : l ∈ ((upCopiesCut k).add starCut).left) : l < (k + 1) • up := by
  cases k with
  | zero =>
    have : l = 0 := by
      simpa [upCopiesCut, Cut.add, starCut, Cut.value, ← zero_eq_gameFromOptions] using hl
    subst l
    change 0 < 1 • up
    simpa only [one_nsmul] using up_pos
  | succ k =>
    have h : l = k • up + star ∨ l = (k + 1) • up := by
      change l ∈ ([k • up].map (· + starCut.value) ++
        [0].map ((upCopiesCut (k + 1)).value + ·)) at hl
      simpa using hl
    rcases h with rfl | rfl
    · have hh := add_lt_add_right star_lt_two_up (k • up)
      simpa only [show k + 1 + 1 = k + 2 by omega, add_nsmul] using hh
    · exact nsmul_up_strictMono (by omega)

/-- The raw Left option of a positive stock of ups can be bypassed to zero. -/
theorem nsmul_up_presentation (k : ℕ) :
    (k + 1) • up = (upCutTo (k • up + star)).value := by
  induction k with
  | zero =>
    simpa only [zero_add, one_nsmul, zero_nsmul, upCutTo, Cut.value] using up_eq_gameFromOptions
  | succ k ih =>
    let P := upCutTo ((k + 1) • up + star)
    have hmono : (k + 1) • up ≤ P.value := by
      rw [ih]
      exact cutTo_mono (add_le_add (nsmul_up_strictMono.monotone (by omega)) le_rfl)
    have hprev : k • up + star ≤ P.value := by
      rw [← upCopiesCut_value k, ← starCut_value, ← Cut.value_add]
      apply Cut.le_iff.mpr
      constructor
      · intro l hl
        exact (lt_of_lt_of_le (left_stock_star_lt k l hl) hmono).not_ge
      · intro r hr
        obtain rfl : r = (k + 1) • up + star := by simpa [P, upCutTo] using hr
        rw [Cut.value_add, upCopiesCut_value, starCut_value]
        exact (add_lt_add_left (nsmul_up_strictMono (show k < k + 1 by omega)) star).not_ge
    rw [← upCopiesCut_value (k + 1 + 1)]
    change (upCopiesCut (k + 1 + 1)).value = P.value
    apply le_antisymm
    · apply Cut.le_iff.mpr
      constructor
      · intro l hl
        obtain rfl : l = (k + 1) • up := by simpa [upCopiesCut] using hl
        rw [← upCopiesCut_value (k + 1)]
        intro h
        exact (Cut.le_iff.mp h).2 _ (by simp [upCopiesCut]) hprev
      · intro r hr
        apply Cut.not_le_right
        simpa [P, upCutTo, upCopiesCut] using hr
    · apply gameFromOptions_le_of_domination
      · intro l hl
        obtain rfl : l = 0 := by simpa [P, upCutTo] using hl
        refine ⟨(k + 1) • up, by simp [upCopiesCut], ?_⟩
        simpa using nsmul_up_strictMono.monotone (Nat.zero_le (k + 1))
      · intro r hr
        exact ⟨r, by simpa [P, upCutTo, upCopiesCut] using hr, le_rfl⟩

/-- A stock of at least two ups with an extra star also has one option per player. -/
theorem nsmul_up_add_star_presentation (k : ℕ) :
    (k + 2) • up + star = (upCutTo ((k + 1) • up)).value := by
  induction k with
  | zero =>
    simpa only [zero_add, one_nsmul, upCutTo, Cut.value] using Affine.two_up_add_star_presentation
  | succ k ih =>
    let P := upCutTo ((k + 2) • up)
    let H := upCutTo ((k + 2) • up + star)
    have hv : H.value = (k + 2 + 1) • up := (nsmul_up_presentation _).symm
    have hL : (H.add starCut).left = [star, (k + 2 + 1) • up] := by
      change [0 + starCut.value, H.value + 0] = _
      simp [hv]
    have hR : (H.add starCut).right = [(k + 2) • up, (k + 2 + 1) • up] := by
      change [((k + 2) • up + star) + starCut.value, H.value + 0] = _
      simp [hv, add_assoc, star_add_star]
    change (k + 2 + 1) • up + star = P.value
    rw [← hv, ← starCut_value, ← Cut.value_add]
    have hpos : 0 ≤ P.value := by
      rw [zero_eq_gameFromOptions]
      apply gameFromOptions_le_iff.mpr
      simp [P, upCutTo, ← zero_eq_gameFromOptions, (show ¬ (k + 2) • up ≤ 0 by
        simpa using (nsmul_up_strictMono (show 0 < k + 2 by omega)).not_ge)]
    have hprev : (k + 2) • up + star ≤ P.value := by
      rw [ih]
      exact cutTo_mono (nsmul_up_strictMono.monotone (by omega))
    apply le_antisymm
    · apply Cut.le_iff.mpr
      constructor
      · intro l hl
        rw [hL] at hl
        rcases (show l = star ∨ l = (k + 2 + 1) • up by simpa using hl) with rfl | rfl
        · rw [← starCut_value]
          intro h
          exact (Cut.le_iff.mp h).2 0 (by simp [starCut]) hpos
        · rw [← hv]
          intro h
          exact (Cut.le_iff.mp h).2 _ (by simp [H, upCutTo]) hprev
      · intro r hr
        apply Cut.not_le_right
        rw [hR]
        simp [P, upCutTo] at hr
        simp [hr]
    · apply gameFromOptions_le_of_domination
      · intro l hl
        obtain rfl : l = 0 := by simpa [P, upCutTo] using hl
        exact ⟨_, by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _),
          by simpa using nsmul_up_strictMono.monotone (Nat.zero_le (k + 2 + 1))⟩
      · intro r hr
        change r ∈ (H.add starCut).right at hr
        rw [hR] at hr
        refine ⟨(k + 2) • up, by simp [P, upCutTo], ?_⟩
        rcases (show r = (k + 2) • up ∨ r = (k + 2 + 1) • up by simpa using hr) with rfl | rfl
        · exact le_rfl
        · exact nsmul_up_strictMono.monotone (by omega)

end Xxoxxo.Robust
end
