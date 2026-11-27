/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Cut
public import Xxoxxo.Game.Negation
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Abel

/-! # Stocks of ups and their finite presentations -/

@[expose] public noncomputable section
namespace Xxoxxo
open Affine

/-- The unshortened option lists for a stock of ups. -/
def upCopiesCut : ℕ → Cut
  | 0 => ⟨[], []⟩
  | n + 1 => ⟨[n • up], [n • up + star]⟩

@[simp] theorem upCopiesCut_value (n : ℕ) : (upCopiesCut n).value = n • up := by
  cases n with
  | zero =>
    change gameFromOptions [] [] = 0 • up
    rw [zero_nsmul, ← zero_eq_gameFromOptions]
  | succ n =>
    have h : (n + 1) • IGame.up.{0} =
        !{{n • IGame.up} | {n • IGame.up + IGame.star}} := by
      rw [← IGame.ofSets_moves' ((n + 1) • IGame.up.{0})]
      simp [IGame.moves_succ_nsmul]
    simpa [upCopiesCut, Cut.value, gameFromOptions, up, star] using (congrArg Game.mk h).symm

/-- The standard presentation of star. -/
def starCut : Cut := ⟨[0], [0]⟩
/-- The standard presentation of up. -/
def upCut : Cut := ⟨[0], [star]⟩

@[simp] theorem starCut_value : starCut.value = star := star_eq_gameFromOptions.symm
@[simp] theorem upCut_value : upCut.value = up := up_eq_gameFromOptions.symm

theorem up_pos : 0 < up := Game.mk_lt_mk.mpr IGame.up_pos

theorem up_star_not_le_zero : ¬up + star ≤ 0 := by
  exact fun h ↦ IGame.zero_fuzzy_up_add_star.2 (Game.mk_le_mk.mp h)

/-- Two ups exceed star, even though a single up is incomparable with it. -/
theorem star_lt_two_up : star < 2 • up := by
  rw [two_nsmul, star, up, ← Game.mk_add, Game.mk_lt_mk]
  exact IGame.star_lt_up_add_up

theorem nsmul_up_strictMono : StrictMono (fun n : ℕ ↦ n • up) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [succ_nsmul, lt_add_iff_pos_right] using up_pos

end Xxoxxo
end
