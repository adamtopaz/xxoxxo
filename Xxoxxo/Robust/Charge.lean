/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.GraphPath
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The charge of graph edits

Distances are measured inside the occupied graph. Each color mark contributes a ball.
An added edge contributes the union of the balls around its two endpoints.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open scoped BigOperators

variable {V : Type}

/-- Keep the edges whose two endpoints lie in the specified finite vertex set. -/
def occupiedGraph (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ s ∧ j ∈ s
  symm := ⟨fun {_ _} h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Removing vertices removes edges from the occupied graph. -/
theorem occupiedGraph_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) :
    occupiedGraph G s ≤ occupiedGraph G t :=
  fun _ _ e => ⟨e.1, h e.2.1, h e.2.2⟩

/-- The occupied vertices within distance `L` of the center, including the center. -/
def markBall (G : SimpleGraph V) (s : Finset V) (L : ℕ) (center : V) : Finset V := by
  classical
  exact s.filter fun v => (occupiedGraph G s).edist center v ≤ L

@[simp] theorem mem_markBall {G : SimpleGraph V} {s : Finset V}
    {L : ℕ} {center v : V} :
    v ∈ markBall G s L center ↔ v ∈ s ∧ (occupiedGraph G s).edist center v ≤ L := by
  classical
  simp [markBall]

/-- Removing occupied vertices can only shrink a mark ball. -/
theorem markBall_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) (L : ℕ) (v : V) :
    markBall G s L v ⊆ markBall G t L v := by
  intro w hw
  obtain ⟨hw, hd⟩ := mem_markBall.mp hw
  exact mem_markBall.mpr ⟨h hw, (SimpleGraph.edist_anti (occupiedGraph_mono G h)).trans hd⟩

theorem self_mem_markBall {G : SimpleGraph V} {s : Finset V} {L : ℕ} {v : V}
    (hv : v ∈ s) : v ∈ markBall G s L v :=
  mem_markBall.mpr ⟨hv, by simp [SimpleGraph.edist_self]⟩

theorem adj_mem_markBall {G : SimpleGraph V} {s : Finset V} {L : ℕ} {v w : V}
    (hv : v ∈ s) (hw : w ∈ s) (he : G.Adj v w) (hL : 0 < L) :
    w ∈ markBall G s L v := by
  have hadj : (occupiedGraph G s).Adj v w := ⟨he, hv, hw⟩
  exact mem_markBall.mpr ⟨hw, by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; exact_mod_cast hL⟩

/-- The vertices whose colors differ from their reference colors. -/
def colorMarks (s : Finset V) (actual reference : V → Stone) : Finset V :=
  s.filter fun v => actual v ≠ reference v

@[simp] theorem mem_colorMarks {s : Finset V} {actual reference : V → Stone} {v : V} :
    v ∈ colorMarks s actual reference ↔ v ∈ s ∧ actual v ≠ reference v := by
  simp [colorMarks]

/-- A mark is either a changed color or an added edge. -/
abbrev Mark (V : Type) := V ⊕ (V × V)

open scoped Classical in
/-- The vertices charged by a single mark. -/
def markRegion (G : SimpleGraph V) (s : Finset V) (L : ℕ) : Mark V → Finset V
  | .inl v => markBall G s L v
  | .inr e => markBall G s L e.1 ∪ markBall G s L e.2

@[simp] theorem mem_markRegion_inr {G : SimpleGraph V} {s : Finset V} {L : ℕ}
    {e : V × V} {v : V} :
    v ∈ markRegion G s L (.inr e) ↔ v ∈ markBall G s L e.1 ∨ v ∈ markBall G s L e.2 := by
  classical
  exact Finset.mem_union

open scoped Classical in
theorem markRegion_mono {G : SimpleGraph V} {s t : Finset V} (h : s ⊆ t)
    (L : ℕ) (m : Mark V) : markRegion G s L m ⊆ markRegion G t L m := by
  cases m with
  | inl => exact markBall_mono G h _ _
  | inr =>
    exact Finset.union_subset_union (markBall_mono G h _ _) (markBall_mono G h _ _)

variable [LinearOrder V]

/-- Added edges are counted once, with ordered endpoints. -/
def edgeMarks (G H : SimpleGraph V) (s : Finset V) : Finset (V × V) := by
  classical
  exact (s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬H.Adj e.1 e.2

@[simp] theorem mem_edgeMarks {G H : SimpleGraph V} {s : Finset V} {e : V × V} :
    e ∈ edgeMarks G H s ↔
      (e.1 ∈ s ∧ e.2 ∈ s) ∧ e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬H.Adj e.1 e.2 := by
  classical
  simp [edgeMarks]

/-- The finite set of all marks on the occupied vertices. -/
def editMarks (G H : SimpleGraph V) (s : Finset V) (actual reference : V → Stone) :
    Finset (Mark V) :=
  (colorMarks s actual reference).disjSum (edgeMarks G H s)

/-- Sum the region sizes over all color marks and added edges. -/
def editCharge (G H : SimpleGraph V) (s : Finset V) (L : ℕ) (actual reference : V → Stone) : ℕ :=
  ∑ m ∈ editMarks G H s actual reference, (markRegion G s L m).card

/-- A mark loses charge when an occupied vertex of its region is removed. -/
theorem card_markRegion_erase_lt {G : SimpleGraph V} {s : Finset V} {L : ℕ}
    {m : Mark V} {v : V} (hv : v ∈ markRegion G s L m) :
    (markRegion G (s.erase v) L m).card < (markRegion G s L m).card := by
  have hs : v ∉ markRegion G (s.erase v) L m := by
    cases m with
    | inl =>
      exact fun h => Finset.notMem_erase _ _ (mem_markBall.mp h).1
    | inr =>
      intro h
      rcases mem_markRegion_inr.mp h with h | h
      all_goals exact Finset.notMem_erase _ _ (mem_markBall.mp h).1
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨markRegion_mono (Finset.erase_subset _ _) _ _, fun eq => hs (eq ▸ hv)⟩

/-- The charge dominates the number of vertices in the union of the mark regions. -/
theorem card_covered_le_editCharge {G H : SimpleGraph V} {s : Finset V} {L : ℕ}
    {actual reference : V → Stone} {t : Finset V}
    (h : ∀ v ∈ t, ∃ m ∈ editMarks G H s actual reference, v ∈ markRegion G s L m) :
    t.card ≤ editCharge G H s L actual reference := by
  classical
  have hsub : t ⊆ (editMarks G H s actual reference).biUnion (markRegion G s L) := by
    intro v hv
    exact Finset.mem_biUnion.mpr (h v hv)
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

end Xxoxxo.Robust
end
