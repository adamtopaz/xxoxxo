/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Charge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Change in charge during a capture -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open scoped BigOperators

variable {V : Type} [LinearOrder V]

@[simp] theorem inl_mem_editMarks {G H : SimpleGraph V} {S : Finset V}
    {a b : V → Stone} {v : V} :
    Sum.inl v ∈ editMarks G H S a b ↔ v ∈ S ∧ a v ≠ b v := by
  simp [editMarks]

@[simp] theorem inr_mem_editMarks {G H : SimpleGraph V} {S : Finset V}
    {a b : V → Stone} {e : V × V} :
    Sum.inr e ∈ editMarks G H S a b ↔
      (e.1 ∈ S ∧ e.2 ∈ S) ∧ e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2 := by
  simp [editMarks]

/-- The reference board loses the same source. It recolors the target only if
the edge used by the actual capture belongs to the reference graph. -/
def referenceSurgery (H : SimpleGraph V) (r : Position V) (p : Stone) (s t : V) :
    Position V := by
  classical
  exact ⟨r.occupied.erase s, if H.Adj s t then Function.update r.color t p else r.color⟩

theorem referenceSurgery_eq_capture {H : SimpleGraph V} {r : Position V} {p : Stone}
    {s t : V} (h : H.Adj s t) : referenceSurgery H r p s t = capture r p s t := by
  simp [referenceSurgery, capture, h]

private theorem sum_region_le {G : SimpleGraph V} {S : Finset V} {L : ℕ} {s : V}
    {M N : Finset (Mark V)} (hm : N ⊆ M) :
    (∑ m ∈ N, (markRegion G (S.erase s) L m).card) ≤
      ∑ m ∈ M, (markRegion G S L m).card := by
  refine (Finset.sum_le_sum fun m _ => Finset.card_le_card
    (markRegion_mono (Finset.erase_subset s S) L m)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => Nat.zero_le _

private theorem sum_region_lt {G : SimpleGraph V} {S : Finset V} {L : ℕ} {s : V}
    {M N : Finset (Mark V)} (hm : N ⊆ M) {q : Mark V} (hq : q ∈ M)
    (hs : s ∈ markRegion G S L q) :
    (∑ m ∈ N, (markRegion G (S.erase s) L m).card) <
      ∑ m ∈ M, (markRegion G S L m).card := by
  classical
  have hf : M.filter (· ∈ N) = N := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hu => ⟨hm hu, hu⟩⟩
  rw [← hf, Finset.sum_filter]
  refine Finset.sum_lt_sum (fun m _ => ?_) ⟨q, hq, ?_⟩
  · split
    · exact Finset.card_le_card (markRegion_mono (Finset.erase_subset s S) L _)
    · exact Nat.zero_le _
  · split
    · exact card_markRegion_erase_lt hs
    · exact Finset.card_pos.mpr ⟨s, hs⟩

private theorem subset_after_reference {G H : SimpleGraph V} {S : Finset V}
    {a b : V → Stone} {p : Stone} {s t : V} :
    editMarks G H (S.erase s) (Function.update a t p) (Function.update b t p) ⊆
      editMarks G H S a b := by
  intro m hm
  cases m with
  | inl v =>
    obtain ⟨hv, hneq⟩ := inl_mem_editMarks.mp hm
    have hvt : v ≠ t := by
      rintro rfl
      simp only [Function.update_self, ne_eq, not_true_eq_false] at hneq
    exact inl_mem_editMarks.mpr ⟨Finset.mem_of_mem_erase hv, by
      simpa only [Function.update_of_ne hvt] using hneq⟩
  | inr e =>
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := inr_mem_editMarks.mp hm
    exact inr_mem_editMarks.mpr ⟨⟨Finset.mem_of_mem_erase h₁, Finset.mem_of_mem_erase h₂⟩, h₃⟩

private theorem subset_after_added {G H : SimpleGraph V} {S : Finset V}
    {a b : V → Stone} {p : Stone} {s t : V} {e : V × V} (he : e.1 = s ∨ e.2 = s) :
    (editMarks G H (S.erase s) (Function.update a t p) b).erase (.inl t) ⊆
      (editMarks G H S a b).erase (.inr e) := by
  intro m hm
  obtain ⟨ht, hmark⟩ := Finset.mem_erase.mp hm
  cases m with
  | inl v =>
    obtain ⟨hv, hneq⟩ := inl_mem_editMarks.mp hmark
    have hvt : v ≠ t := fun h => ht (congrArg Sum.inl h)
    exact Finset.mem_erase.mpr ⟨by simp, inl_mem_editMarks.mpr ⟨Finset.mem_of_mem_erase hv, by
      simpa only [Function.update_of_ne hvt] using hneq⟩⟩
  | inr d =>
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := inr_mem_editMarks.mp hmark
    refine Finset.mem_erase.mpr ⟨?_,
      inr_mem_editMarks.mpr ⟨⟨Finset.mem_of_mem_erase h₁, Finset.mem_of_mem_erase h₂⟩, h₃⟩⟩
    intro h
    have heq := Sum.inr.inj h
    subst d
    rcases he with eq | eq
    · exact (Finset.mem_erase.mp h₁).1 eq
    · exact (Finset.mem_erase.mp h₂).1 eq

private theorem charge_lt_after_added {G H : SimpleGraph V} {S : Finset V} {L : ℕ}
    {a b : V → Stone} {p : Stone} {s t : V} {e : V × V}
    (he : Sum.inr e ∈ editMarks G H S a b) (hs : e.1 = s ∨ e.2 = s)
    (ht : e.1 = t ∨ e.2 = t) (hS : s ∈ S) :
    editCharge G H (S.erase s) L (Function.update a t p) b < editCharge G H S L a b := by
  classical
  let N := editMarks G H (S.erase s) (Function.update a t p) b
  let M := editMarks G H S a b
  have hsub : N.erase (.inl t) ⊆ M.erase (.inr e) := subset_after_added hs
  have hsum := sum_region_le (G := G) (L := L) (S := S) (s := s) hsub
  have hs' : s ∈ markRegion G S L (.inr e) := by
    apply mem_markRegion_inr.mpr
    rcases hs with h | h
    · exact Or.inl (h.symm ▸ self_mem_markBall hS)
    · exact Or.inr (h.symm ▸ self_mem_markBall hS)
  have hregion : (markRegion G (S.erase s) L (.inl t)).card <
      (markRegion G S L (.inr e)).card := by
    refine (Finset.card_le_card ?_).trans_lt (card_markRegion_erase_lt hs')
    intro v hv
    apply mem_markRegion_inr.mpr
    rcases ht with h | h
    · exact Or.inl (h.symm ▸ hv)
    · exact Or.inr (h.symm ▸ hv)
  change (∑ m ∈ N, (markRegion G (S.erase s) L m).card) <
    ∑ m ∈ M, (markRegion G S L m).card
  rw [← Finset.sum_erase_add M _ he]
  by_cases hn : Sum.inl t ∈ N
  · rw [← Finset.sum_erase_add N _ hn]
    exact Nat.add_lt_add_of_le_of_lt hsum hregion
  · rw [Finset.erase_eq_of_notMem hn] at hsum
    exact hsum.trans_lt (Nat.lt_add_of_pos_right (Finset.card_pos.mpr ⟨s, hs'⟩))

/-- A capture never increases the charge. The charge drops when an added edge
is used or the removed source lies in an old mark region. -/
theorem editCharge_capture {G H : SimpleGraph V} {a b : Position V}
    {L : ℕ} {p : Stone} {s t : V} (hm : Legal G a p s t) :
    let old := editCharge G H a.occupied L a.color b.color
    let new := editCharge G H (capture a p s t).occupied L (capture a p s t).color
      (referenceSurgery H b p s t).color
    new ≤ old ∧ (¬ H.Adj s t ∨
      (∃ m ∈ editMarks G H a.occupied a.color b.color, s ∈ markRegion G a.occupied L m) →
      new < old) := by
  classical
  dsimp [capture, referenceSurgery]
  by_cases h : H.Adj s t
  · rw [ite_eq_left h]
    refine ⟨sum_region_le subset_after_reference, ?_⟩
    rintro (hn | ⟨m, hmem, hs⟩)
    · exact (hn h).elim
    · exact sum_region_lt subset_after_reference hmem hs
  · rw [ite_eq_right h]
    have hltne := hm.2.2.1.ne
    have hs : s < t ∨ t < s := lt_or_gt_of_ne hltne
    have hlt : editCharge G H (a.occupied.erase s) L (Function.update a.color t p) b.color <
        editCharge G H a.occupied L a.color b.color := by
      rcases hs with hst | hts
      · exact charge_lt_after_added (e := (s,t))
          (inr_mem_editMarks.mpr ⟨⟨hm.1, hm.2.1⟩, hst, hm.2.2.1, h⟩)
          (Or.inl rfl) (Or.inr rfl) hm.1
      · exact charge_lt_after_added (e := (t,s))
          (inr_mem_editMarks.mpr ⟨⟨hm.2.1, hm.1⟩, hts, hm.2.2.1.symm, fun he => h he.symm⟩)
          (Or.inr rfl) (Or.inl rfl) hm.1
    exact ⟨hlt.le, fun _ => hlt⟩

end Xxoxxo.Robust
end
