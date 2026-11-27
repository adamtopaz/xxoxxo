/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game
public import Xxoxxo.Board

/-! # The exact reductions used by the finite Clobber evaluators -/

public section

namespace Xxoxxo

universe u

/-- An additional Left option below a retained Left option does not change a cut. -/
theorem drop_dominated_left {L R : List Game.{u}} {x y : Game.{u}}
    (hy : y ∈ L) (hxy : x ≤ y) :
    gameFromOptions (x :: L) R = gameFromOptions L R := by
  apply le_antisymm
  · apply gameFromOptions_le_of_domination
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, hy, hxy⟩
      · exact ⟨a, ha, le_rfl⟩
    · exact fun a ha => ⟨a, ha, le_rfl⟩
  · exact gameFromOptions_le_of_domination
      (fun a ha => ⟨a, List.mem_cons_of_mem _ ha, le_rfl⟩) (fun a ha => ⟨a, ha, le_rfl⟩)

/-- An additional Right option above a retained Right option does not change a cut. -/
theorem drop_dominated_right {L R : List Game.{u}} {x y : Game.{u}}
    (hy : y ∈ R) (hyx : y ≤ x) :
    gameFromOptions L (x :: R) = gameFromOptions L R := by
  apply le_antisymm
  · exact gameFromOptions_le_of_domination (fun a ha => ⟨a, ha, le_rfl⟩)
      (fun a ha => ⟨a, List.mem_cons_of_mem _ ha, le_rfl⟩)
  · apply gameFromOptions_le_of_domination
    · exact fun a ha => ⟨a, ha, le_rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, hy, hyx⟩
      · exact ⟨a, ha, le_rfl⟩

/-- A Left option with a Right reply below the original cut can be replaced by the
Left options of that reply. The chosen presentations determine which moves are available. -/
theorem bypass_reversible_left {L R L₁ R₁ L₂ R₂ : List Game.{u}}
    (reply : gameFromOptions L₂ R₂ ∈ R₁)
    (reverse : gameFromOptions L₂ R₂ ≤ gameFromOptions (gameFromOptions L₁ R₁ :: L) R) :
    gameFromOptions (gameFromOptions L₁ R₁ :: L) R = gameFromOptions (L₂ ++ L) R := by
  let A := gameFromOptions L₁ R₁
  let B := gameFromOptions L₂ R₂
  let G := gameFromOptions (A :: L) R
  let H := gameFromOptions (L₂ ++ L) R
  have hG := gameFromOptions_le_iff.mp (le_refl G)
  have hH := gameFromOptions_le_iff.mp (le_refl H)
  have hB := gameFromOptions_le_iff.mp (le_refl B)
  have lower : H ≤ G := by
    refine gameFromOptions_le_iff.mpr ⟨?_, hH.2⟩
    intro l hl hle
    rcases List.mem_append.mp hl with hl | hl
    · exact hB.1 l hl (reverse.trans hle)
    · exact hG.1 l (List.mem_cons_of_mem _ hl) hle
  have hb : B ≤ H := gameFromOptions_le_iff.mpr
    ⟨fun l hl => hH.1 l (List.mem_append_left _ hl),
      fun r hr hle => hG.2 r hr (hle.trans reverse)⟩
  refine le_antisymm (gameFromOptions_le_iff.mpr ⟨?_, hG.2⟩) lower
  intro l hl hle
  rcases List.mem_cons.mp hl with rfl | hl
  · exact (gameFromOptions_le_iff.mp (le_refl A)).2 B reply (hb.trans hle)
  · exact hH.1 l (List.mem_append_right _ hl) hle

/-- A Right option with a Left reply above the original cut can be replaced by the
Right options of that reply. -/
theorem bypass_reversible_right {L R L₁ R₁ L₂ R₂ : List Game.{u}}
    (reply : gameFromOptions L₂ R₂ ∈ L₁)
    (reverse : gameFromOptions L (gameFromOptions L₁ R₁ :: R) ≤ gameFromOptions L₂ R₂) :
    gameFromOptions L (gameFromOptions L₁ R₁ :: R) = gameFromOptions L (R₂ ++ R) := by
  let A := gameFromOptions L₁ R₁
  let B := gameFromOptions L₂ R₂
  let G := gameFromOptions L (A :: R)
  let H := gameFromOptions L (R₂ ++ R)
  have hG := gameFromOptions_le_iff.mp (le_refl G)
  have hH := gameFromOptions_le_iff.mp (le_refl H)
  have hB := gameFromOptions_le_iff.mp (le_refl B)
  have upper : G ≤ H := by
    refine gameFromOptions_le_iff.mpr ⟨hH.1, ?_⟩
    intro r hr hle
    rcases List.mem_append.mp hr with hr | hr
    · exact hB.2 r hr (hle.trans reverse)
    · exact hG.2 r (List.mem_cons_of_mem _ hr) hle
  have hb : H ≤ B := gameFromOptions_le_iff.mpr
    ⟨fun l hl hle => hG.1 l hl (reverse.trans hle),
      fun r hr => hH.2 r (List.mem_append_left _ hr)⟩
  refine le_antisymm upper (gameFromOptions_le_iff.mpr ⟨hG.1, ?_⟩)
  intro r hr hle
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (gameFromOptions_le_iff.mp (le_refl A)).1 B reply (hle.trans hb)
  · exact hH.2 r (List.mem_append_right _ hr) hle

/-- A monochromatic board has no captures for either player. -/
theorem value_of_one_color (w : Word) (c : Stone) (hc : ∀ a ∈ w, a = c) : value w = 0 := by
  have hnone (p : Stone) : fragments w p = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro pair hm
    obtain ⟨i, _, d, h, _⟩ := mem_fragments.mp hm
    exact Stone.other_ne_self p ((hc _ (List.mem_of_getElem? h.2.2)).trans
      (hc _ (List.mem_of_getElem? h.1)).symm)
  rw [value_eq_gameFromOptions, zero_eq_gameFromOptions]
  simp [optionValues, hnone]

end Xxoxxo

end
