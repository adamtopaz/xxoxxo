/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.BipartiteResidue
public import Xxoxxo.Game.Up
import Mathlib.Data.Fintype.BigOperators

/-! # Balanced positions on complete bipartite graphs

After two alternating captures the total color imbalance returns to zero.
In residue zero every first move admits a reply. In nonzero residue play
can end after the first move. Comparison with star handles both possibilities.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Affine

variable {V : Type} [DecidableEq V] (side : V → Bool)

private abbrev board (x : Position V) := value (completeBipartite side) x

private def boardCut (x : Position V) : Cut :=
  ⟨options (completeBipartite side) x .x, options (completeBipartite side) x .o⟩

private theorem boardCut_value (x : Position V) : (boardCut side x).value = board side x :=
  (value_eq_gameFromOptions ..).symm

private theorem mem_left (x : Position V) (g : Game.{0}) :
    g ∈ (boardCut side x).left ↔ ∃ s t, Legal (completeBipartite side) x .x s t ∧
      g = board side (capture x .x s t) := mem_options

private theorem mem_right (x : Position V) (g : Game.{0}) :
    g ∈ (boardCut side x).right ↔ ∃ s t, Legal (completeBipartite side) x .o s t ∧
      g = board side (capture x .o s t) := mem_options

private theorem board_nonpos (x : Position V) :
    board side x ≤ 0 ↔ ∀ l ∈ (boardCut side x).left, ¬0 ≤ l := by
  rw [← boardCut_value, zero_eq_gameFromOptions, Cut.value, gameFromOptions_le_iff]
  simp [← zero_eq_gameFromOptions]

private theorem board_nonneg (x : Position V) :
    0 ≤ board side x ↔ ∀ r ∈ (boardCut side x).right, ¬r ≤ 0 := by
  rw [← boardCut_value, zero_eq_gameFromOptions, Cut.value, gameFromOptions_le_iff]
  simp [← zero_eq_gameFromOptions]

private theorem terminal_value {x : Position V} (h : ¬Playable (completeBipartite side) x) :
    board side x = 0 := value_zero_of_no_captures _ _ fun p s t hm ↦
      h ((playable_iff p).mpr ⟨s, t, hm⟩)

private theorem reply_restores {x : Position V} (hx : imbalance x = 0) {p : Stone} {s t a b : V}
    (h : Legal (completeBipartite side) x p s t)
    (hr : Legal (completeBipartite side) (capture x p s t) p.other a b) :
    imbalance (capture (capture x p s t) p.other a b) = 0 ∧
    sideDifference side (capture (capture x p s t) p.other a b) % 3 =
      sideDifference side x % 3 := by
  constructor
  · rw [imbalance_capture hr, imbalance_capture h, hx]
    cases p <;> decide
  · exact (residue_capture side (fun _ _ h ↦ h) hr).trans (residue_capture side (fun _ _ h ↦ h) h)

/-- A balanced complete bipartite position is zero or star according to its conserved residue. -/
theorem balanced_bipartite_value (x : Position V) (hx : imbalance x = 0) :
    value (completeBipartite side) x = if sideDifference side x % 3 = 0 then 0 else star := by
  classical
  change board side x = _
  have grand {p : Stone} {s t a b : V} (h : Legal (completeBipartite side) x p s t)
      (hr : Legal (completeBipartite side) (capture x p s t) p.other a b) :
      board side (capture (capture x p s t) p.other a b) =
        if sideDifference side x % 3 = 0 then 0 else star := by
    obtain ⟨hb, he⟩ := reply_restores side hx h hr
    simpa only [he] using balanced_bipartite_value _ hb
  split_ifs with hzero
  · have reply {p : Stone} {s t : V} (h : Legal (completeBipartite side) x p s t) :
        ∃ a b, Legal (completeBipartite side) (capture x p s t) p.other a b := by
      apply (playable_iff p.other).mp
      by_contra hm
      have hi := imbalance_capture h
      rw [hx, zero_add] at hi
      have he := (residue_capture side (fun _ _ h ↦ h) h).trans hzero
      have hsign : stoneSign p = 1 ∨ stoneSign p = -1 := by cases p <;> decide
      have ht := terminal_sideDifference side _ hm (by omega) (by omega)
      omega
    apply le_antisymm
    · apply (board_nonpos side x).mpr
      intro l hl hle
      obtain ⟨s, t, h, rfl⟩ := (mem_left side x l).mp hl
      obtain ⟨a, b, hr⟩ := reply h
      have he := grand h hr
      rw [ite_eq_left hzero] at he
      exact (board_nonneg side _).mp hle 0 ((mem_right side _ _).mpr ⟨a, b, hr, he.symm⟩) le_rfl
    · apply (board_nonneg side x).mpr
      intro r hr hle
      obtain ⟨s, t, h, rfl⟩ := (mem_right side x r).mp hr
      obtain ⟨a, b, hl⟩ := reply h
      have he := grand h hl
      rw [ite_eq_left hzero] at he
      exact (board_nonpos side _).mp hle 0 ((mem_left side _ _).mpr ⟨a, b, hl, he.symm⟩) le_rfl
  · have active : Playable (completeBipartite side) x := by
      by_contra h
      have hh := terminal_sideDifference side x h (by omega) (by omega)
      omega
    have lwin {s t : V} (h : Legal (completeBipartite side) x .x s t) :
        0 ≤ board side (capture x .x s t) := by
      apply (board_nonneg side _).mpr
      intro r hopt
      obtain ⟨a, b, hr, rfl⟩ := (mem_right side _ _).mp hopt
      have he := grand h hr
      simp only [Stone.other, ite_eq_right hzero] at he
      rw [he]
      exact IGame.star_fuzzy_zero.not_le
    have rwin {s t : V} (h : Legal (completeBipartite side) x .o s t) :
        board side (capture x .o s t) ≤ 0 := by
      apply (board_nonpos side _).mpr
      intro l hopt
      obtain ⟨a, b, hl, rfl⟩ := (mem_left side _ _).mp hopt
      have he := grand h hl
      simp only [Stone.other, ite_eq_right hzero] at he
      rw [he]
      exact IGame.star_fuzzy_zero.not_ge
    rw [← boardCut_value side x, ← starCut_value]
    apply le_antisymm <;> apply Cut.le_iff.mpr <;> constructor
    · intro l hl
      obtain ⟨s, t, h, rfl⟩ := (mem_left side x l).mp hl
      by_cases hy : Playable (completeBipartite side) (capture x .x s t)
      · obtain ⟨a, b, hr⟩ := (playable_iff .o).mp hy
        have he := grand h hr
        rw [ite_eq_right hzero] at he
        rw [← boardCut_value, starCut_value]
        exact Cut.not_le_right ((mem_right side _ _).mpr ⟨a, b, hr, he.symm⟩)
      · rw [terminal_value side hy, starCut_value]
        exact IGame.star_fuzzy_zero.not_le
    · intro r hr
      obtain rfl : r = 0 := by simpa [starCut] using hr
      obtain ⟨s, t, h⟩ := (playable_iff .o).mp active
      rw [boardCut_value, board_nonneg]
      exact fun he ↦ he _ ((mem_right side _ _).mpr ⟨s, t, h, rfl⟩) (rwin h)
    · intro l hl
      obtain rfl : l = 0 := by simpa [starCut] using hl
      obtain ⟨s, t, h⟩ := active
      rw [boardCut_value, board_nonpos]
      exact fun he ↦ he _ ((mem_left side _ _).mpr ⟨s, t, h, rfl⟩) (lwin h)
    · intro r hr
      obtain ⟨s, t, h, rfl⟩ := (mem_right side x r).mp hr
      by_cases hy : Playable (completeBipartite side) (capture x .o s t)
      · obtain ⟨a, b, hl⟩ := hy
        have he := grand h hl
        rw [ite_eq_right hzero] at he
        rw [← boardCut_value, starCut_value]
        exact Cut.not_ge_left ((mem_left side _ _).mpr ⟨a, b, hl, he.symm⟩)
      · rw [terminal_value side hy, starCut_value]
        exact IGame.star_fuzzy_zero.not_ge
termination_by x.occupied.card
decreasing_by exact (capture_card_lt hr).trans (capture_card_lt h)

/-- The bipartition for two equally sized sides. -/
def oppositeSide {n : ℕ} : Fin n ⊕ Fin n → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)

/-- All vertices of the first side are black and all vertices of the second are white. -/
def oppositePosition (n : ℕ) : Position (Fin n ⊕ Fin n) :=
  ⟨Finset.univ, Sum.elim (fun _ ↦ .x) (fun _ ↦ .o)⟩

/-- The balanced graph with opposite monochromatic sides is zero exactly at multiples of three. -/
theorem opposite_bipartite_value (n : ℕ) :
    value (completeBipartite oppositeSide) (oppositePosition n) = if 3 ∣ n then 0 else star := by
  have hd : imbalance (oppositePosition n) = 0 := by
    simp [imbalance, oppositePosition, Fintype.sum_sum_type, stoneSign]
  rw [balanced_bipartite_value _ _ hd]
  have he : sideDifference oppositeSide (oppositePosition n) = (n : ℤ) + n := by
    simp [sideDifference, oppositePosition, oppositeSide, Fintype.sum_sum_type, sideSign, stoneSign]
  rw [he]
  have h : ((n : ℤ) + n) % 3 = 0 ↔ 3 ∣ n := by omega
  simp only [h]

end Xxoxxo.Robust
end
