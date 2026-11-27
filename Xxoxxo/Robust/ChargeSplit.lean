/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Repair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Charge adds over disconnected occupied parts -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open scoped BigOperators
open SimpleGraph

variable {V : Type} [LinearOrder V]

private theorem walk_in_part {G : SimpleGraph V} {a : Position V} {A B : Finset V}
    (sep : Separation G a A B) {u v : V} (w : (occupiedGraph G a.occupied).Walk u v)
    (hu : u ∈ A) :
    ∃ q : (occupiedGraph G (restrict a A).occupied).Walk u v,
      q.length = w.length ∧ v ∈ A := by
  induction w with
  | nil => exact ⟨.nil, rfl, hu⟩
  | @cons u v z h w ih =>
    have hv : v ∈ A := by
      rcases sep.mem_or_mem h.2.2 with hv | hv
      · exact hv
      · exact (sep.no_edges u hu v hv h.1).elim
    obtain ⟨q, hq, hz⟩ := ih hv
    exact ⟨.cons ⟨h.1, Finset.mem_inter.mpr ⟨h.2.1, hu⟩, Finset.mem_inter.mpr ⟨h.2.2,hv⟩⟩ q,
      by change q.length + 1 = w.length + 1; rw [hq], hz⟩

private theorem ball_restrict {G : SimpleGraph V} {a : Position V} {A B : Finset V}
    (sep : Separation G a A B) (L : ℕ) {v : V} (hv : v ∈ A) :
    markBall G (restrict a A).occupied L v = markBall G a.occupied L v := by
  apply Finset.Subset.antisymm (markBall_mono G Finset.inter_subset_left L v)
  intro u hu
  obtain ⟨hu, hd⟩ := mem_markBall.mp hu
  have hne : (occupiedGraph G a.occupied).edist v u ≠ ⊤ := by
    intro he
    simp [he] at hd
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
  obtain ⟨q, hq, huA⟩ := walk_in_part sep w hv
  exact mem_markBall.mpr ⟨Finset.mem_inter.mpr ⟨hu, huA⟩, q.edist_le.trans (by rwa [hq, hw])⟩

private def markIn (S : Finset V) : Mark V → Prop
  | .inl v => v ∈ S
  | .inr e => e.1 ∈ S

open scoped Classical in
private theorem marks_restrict {G H : SimpleGraph V} {a : Position V} {A B : Finset V}
    (sep : Separation G a A B) (b : Position V) :
    editMarks G H (restrict a A).occupied a.color b.color =
      (editMarks G H a.occupied a.color b.color).filter (markIn A) := by
  classical
  ext m
  cases m with
  | inl v =>
    simp only [Finset.mem_filter, markIn, inl_mem_editMarks, restrict, Finset.mem_inter]
    tauto
  | inr e =>
    simp only [Finset.mem_filter, markIn, inr_mem_editMarks, restrict, Finset.mem_inter]
    constructor
    · tauto
    · rintro ⟨⟨⟨h₁,h₂⟩, hlt, hG, hH⟩, h₃⟩
      have h₄ : e.2 ∈ A := by
        rcases sep.mem_or_mem h₂ with h₂ | h₂
        · exact h₂
        · exact (sep.no_edges e.1 h₃ e.2 h₂ hG).elim
      exact ⟨⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩,hlt,hG,hH⟩

private theorem region_restrict {G H : SimpleGraph V} {a b : Position V} {A B : Finset V}
    (sep : Separation G a A B) (L : ℕ) {m : Mark V}
    (hm : m ∈ editMarks G H a.occupied a.color b.color) (hA : markIn A m) :
    markRegion G (restrict a A).occupied L m = markRegion G a.occupied L m := by
  cases m with
  | inl v => exact ball_restrict sep L hA
  | inr e =>
    obtain ⟨⟨_,h₂⟩, _, hG, _⟩ := inr_mem_editMarks.mp hm
    have htarget : e.2 ∈ A := by
      rcases sep.mem_or_mem h₂ with h₂ | h₂
      · exact h₂
      · exact (sep.no_edges e.1 hA e.2 h₂ hG).elim
    ext u
    simp only [mem_markRegion_inr, ball_restrict sep L hA, ball_restrict sep L htarget]

/-- Edit charge is additive when the occupied graph is separated into two parts. -/
theorem editCharge_add_restrict {G H : SimpleGraph V} {a : Position V}
    {A B : Finset V} (sep : Separation G a A B) (b : Position V) (L : ℕ) :
    editCharge G H (restrict a A).occupied L a.color b.color +
      editCharge G H (restrict a B).occupied L a.color b.color =
      editCharge G H a.occupied L a.color b.color := by
  classical
  have hval {m : Mark V} (hm : m ∈ editMarks G H a.occupied a.color b.color) :
      markIn B m ↔ ¬markIn A m := by
    have h (v : V) (hv : v ∈ a.occupied) : v ∈ B ↔ v ∉ A := by
      constructor
      · exact fun hB hA => Finset.disjoint_left.mp sep.disjoint hA hB
      · exact fun hA => (sep.mem_or_mem hv).resolve_left hA
    cases m with
    | inl v => exact h v (inl_mem_editMarks.mp hm).1
    | inr e => exact h e.1 (inr_mem_editMarks.mp hm).1.1
  have hsum {S T : Finset V} (sep : Separation G a S T) :
      editCharge G H (restrict a S).occupied L a.color b.color =
        ∑ m ∈ (editMarks G H a.occupied a.color b.color).filter (markIn S),
          (markRegion G a.occupied L m).card := by
    unfold editCharge
    rw [marks_restrict sep b]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
    rw [region_restrict sep L h₁ h₂]
  rw [hsum sep, hsum sep.symm]
  have hfilters :
      (editMarks G H a.occupied a.color b.color).filter (markIn B) =
        (editMarks G H a.occupied a.color b.color).filter (fun m => ¬markIn A m) := by
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right hval
  rw [hfilters]
  exact Finset.sum_filter_add_sum_filter_not _ _ (fun m => (markRegion G a.occupied L m).card)

end Xxoxxo.Robust
end
