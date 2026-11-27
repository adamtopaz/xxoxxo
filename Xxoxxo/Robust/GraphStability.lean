/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ChargeSplit
public import Xxoxxo.Robust.GraphBound
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-! # Stability for occupied networks with a controlled reference family -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

variable {V : Type} [LinearOrder V]

/-- A reference family closed under component restriction and deletion of one source. -/
structure ReferenceModel (H : SimpleGraph V) (L E : ℕ) where
  /-- Membership in the reference family includes every allowed phase and endpoint color. -/
  clean : Position V → Prop
  /-- All reference components remain clean under restriction. -/
  restrict_clean : ∀ b, clean b → ∀ S, clean (restrict b S)
  /-- The reference surgery stays in the family. -/
  surgery_clean : ∀ b, clean b → ∀ (p : Stone) (s t : V), s ∈ b.occupied → t ∈ b.occupied →
    clean (referenceSurgery H b p s t)
  /-- The reference value changes by at most E copies of up in a surgery. -/
  surgery_bound : ∀ b, clean b → ∀ (p : Stone) (s t : V), s ∈ b.occupied → t ∈ b.occupied →
    Within E (value H b) (value H (referenceSurgery H b p s t))
  /-- No long simple reference path is monochromatic. -/
  no_long_run : ∀ b, clean b → NoLongRun H b L

/-- The finite cut with the legal captures of a graph position. -/
def graphCut (G : SimpleGraph V) (a : Position V) : Cut := ⟨options G a .x, options G a .o⟩

@[simp] theorem graphCut_value (G : SimpleGraph V) (a : Position V) :
    (graphCut G a).value = value G a := (value_eq_gameFromOptions G a).symm

@[simp] theorem graphCut_options (G : SimpleGraph V) (a : Position V) (p : Player) :
    (graphCut G a).options p = options G a (playerStone p) := by cases p <;> rfl

namespace ReferenceModel

variable {G H : SimpleGraph V} {L E : ℕ} (M : ReferenceModel H L E)

private structure State where
  actual : Position V
  reference : Position V
  occupied_eq : actual.occupied = reference.occupied
  clean : M.clean reference

private def State.play (x : M.State) (p : Player) (s t : V)
    (hm : Legal G x.actual (playerStone p) s t) : M.State :=
  ⟨capture x.actual (playerStone p) s t,
    referenceSurgery H x.reference (playerStone p) s t,
    congrArg (fun S : Finset V => S.erase s) x.occupied_eq,
    M.surgery_clean _ x.clean _ _ _ (x.occupied_eq ▸ hm.1) (x.occupied_eq ▸ hm.2.1)⟩

private def State.part (x : M.State) (S : Finset V) : M.State :=
  ⟨restrict x.actual S, restrict x.reference S, congrArg (· ∩ S) x.occupied_eq,
    M.restrict_clean _ x.clean _⟩

private def system (G : SimpleGraph V) : StabilityData M.State where
  actual x := graphCut G x.actual
  reference x := graphCut H x.reference
  size x := x.actual.occupied.card
  charge x := editCharge G H x.actual.occupied L x.actual.color x.reference.color
  move p x y := ∃ s t, ∃ hm : Legal G x.actual (playerStone p) s t, y = x.play M p s t hm

private theorem value_of_no_mark (hedge : H ≤ G) (x : M.State)
    (hcenter : ¬ ∃ v, MarkCenter G H x.actual x.reference v) :
    value G x.actual = value H x.reference := by
  apply value_congr_occupied x.occupied_eq
  · intro v hv
    by_contra hn
    exact hcenter ⟨v, Or.inl (inl_mem_editMarks.mpr ⟨hv,hn⟩)⟩
  · intro u hu v hv
    refine ⟨?_, fun hh => hedge hh⟩
    intro he
    by_contra hn
    exact hcenter ⟨u, added_edge_center ⟨he,hu,hv⟩ hn⟩

private theorem exists_separation (G : SimpleGraph V) (a : Position V)
    (hdis : ¬ OccupiedConnected G a.occupied) :
    ∃ A B, Separation G a A B ∧ A.Nonempty ∧ B.Nonempty := by
  classical
  obtain ⟨u,hdis⟩ := not_forall.mp (show ¬ ∀ u ∈ a.occupied, ∀ v ∈ a.occupied,
    (occupiedGraph G a.occupied).Reachable u v from hdis)
  obtain ⟨hu,hdis⟩ := Classical.not_imp.mp hdis
  obtain ⟨v,hdis⟩ := not_forall.mp hdis
  obtain ⟨hv,hn⟩ := Classical.not_imp.mp hdis
  let D := occupiedGraph G a.occupied
  let A := a.occupied.filter (D.Reachable u)
  let B := a.occupied.filter (fun v => ¬ D.Reachable u v)
  have ha (v : V) : v ∈ A ↔ v ∈ a.occupied ∧ D.Reachable u v := Finset.mem_filter
  have hb (v : V) : v ∈ B ↔ v ∈ a.occupied ∧ ¬ D.Reachable u v := Finset.mem_filter
  refine ⟨A,B,⟨?_, ?_, ?_⟩,⟨u, (ha u).mpr ⟨hu, SimpleGraph.Reachable.rfl⟩⟩,
    ⟨v,(hb v).mpr ⟨hv,hn⟩⟩⟩
  · ext w
    simp only [Finset.mem_union, ha, hb]
    by_cases hr : D.Reachable u w <;> simp [hr]
  · rw [Finset.disjoint_left]
    exact fun w hA hB => ((hb w).mp hB).2 ((ha w).mp hA).2
  · intro i hi j hj hG
    obtain ⟨hi, hr⟩ := (ha i).mp hi
    obtain ⟨hj, hn⟩ := (hb j).mp hj
    exact hn (hr.trans (SimpleGraph.Adj.reachable (show D.Adj i j from ⟨hG,hi,hj⟩)))

private theorem split_system (hedge : H ≤ G) (x : M.State)
    (hdis : ¬ OccupiedConnected G x.actual.occupied) :
    ∃ a b, (M.system G).Split x a b := by
  obtain ⟨A,B,hAB,hA,hB⟩ := exists_separation G x.actual hdis
  have hlt (S T : Finset V) (h : Separation G x.actual S T) (hT : T.Nonempty) :
      (restrict x.actual S).occupied.card < x.actual.occupied.card := by
    obtain ⟨v,hv⟩ := hT
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    intro he
    have hv' : v ∈ x.actual.occupied := h.cover ▸ Finset.mem_union_right _ hv
    exact Finset.disjoint_left.mp h.disjoint (Finset.mem_inter.mp (he.symm ▸ hv')).2 hv
  refine ⟨x.part M A, x.part M B, hlt A B hAB hB, hlt B A hAB.symm hA, ?_, ?_, ?_⟩
  · simp only [system, State.part, graphCut_value]
    exact value_eq_add_restrict G x.actual A B hAB.cover hAB.disjoint hAB.no_edges
  · simp only [system, State.part, graphCut_value]
    exact value_eq_add_restrict H x.reference A B (hAB.cover.trans x.occupied_eq)
      hAB.disjoint (fun _ hi _ hj h => hAB.no_edges _ hi _ hj (hedge h))
  · exact editCharge_add_restrict hAB x.reference L

private theorem same_reference_move (hedge : H ≤ G) (x : M.State) (p : Player) (s t : V)
    (hm : Legal H x.reference (playerStone p) s t)
    (hs : x.actual.color s = x.reference.color s) (ht : x.actual.color t = x.reference.color t) :
    Legal G x.actual (playerStone p) s t :=
  ⟨x.occupied_eq.symm ▸ hm.1, x.occupied_eq.symm ▸ hm.2.1, hedge hm.2.2.1,
    hs.trans hm.2.2.2.1, ht.trans hm.2.2.2.2⟩

private theorem repair (x : M.State) (p : Player) (s t : V)
    (hm : Legal G x.actual (playerStone p) s t)
    (h : ¬ H.Adj s t ∨ Covered G H x.actual x.reference L s) :
    (M.system G).Repair E p x (x.play M p s t hm) := by
  refine ⟨⟨s,t,hm,rfl⟩, (editCharge_capture hm).2 h, ?_⟩
  simpa only [system, graphCut_value, State.play] using
    M.surgery_bound x.reference x.clean _ _ _ (x.occupied_eq ▸ hm.1) (x.occupied_eq ▸ hm.2.1)

private theorem active_system (hedge : H ≤ G) (hL : 0 < L) (x : M.State)
    (hconn : OccupiedConnected G x.actual.occupied)
    (hmark : ∃ v, MarkCenter G H x.actual x.reference v)
    (hmix : ∃ u v, Legal G x.actual .x u v) : (M.system G).Active E x := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨s,t,hm,hcov⟩ :=
      repair_moves_exist x.occupied_eq (M.no_long_run _ x.clean) hconn hmark hmix (playerStone p)
    exact ⟨_, M.repair x p s t hm (Or.inr hcov)⟩
  · rintro p y ⟨s,t,hm,rfl⟩
    by_cases href : H.Adj s t
    · by_cases hs : x.actual.color s = x.reference.color s
      · by_cases ht : x.actual.color t = x.reference.color t
        · have h : Legal H x.reference (playerStone p) s t :=
            ⟨x.occupied_eq ▸ hm.1, x.occupied_eq ▸ hm.2.1, href, hs.symm.trans hm.2.2.2.1,
              ht.symm.trans hm.2.2.2.2⟩
          left
          simp only [system, graphCut_value, graphCut_options, State.play, mem_options]
          exact ⟨s,t,h,congrArg (value H) (referenceSurgery_eq_capture href)⟩
        · right
          have hm' := (inl_mem_editMarks (G := G) (H := H)).mpr ⟨hm.2.1,ht⟩
          exact M.repair x p s t hm
            (Or.inr ⟨.inl t,hm',adj_mem_markBall hm.2.1 hm.1 hm.2.2.1.symm hL⟩)
      · right
        have hm' := (inl_mem_editMarks (G := G) (H := H)).mpr ⟨hm.1,hs⟩
        exact M.repair x p s t hm (Or.inr ⟨.inl s,hm',self_mem_markBall hm.1⟩)
    · exact Or.inr (M.repair x p s t hm (Or.inl href))
  · intro p g hg
    simp only [system, graphCut_options, mem_options] at hg
    obtain ⟨s,t,hm,rfl⟩ := hg
    by_cases hs : x.actual.color s = x.reference.color s
    · by_cases ht : x.actual.color t = x.reference.color t
      · have hm' := M.same_reference_move hedge x p s t hm hs ht
        exact Or.inl ⟨_,⟨s,t,hm',rfl⟩, by
          simp only [system, graphCut_value, State.play, referenceSurgery_eq_capture hm.2.2.1]⟩
      · right
        simpa only [system, graphCut_value, referenceSurgery_eq_capture hm.2.2.1] using
          M.surgery_bound x.reference x.clean (playerStone p) s t hm.1 hm.2.1
    · right
      simpa only [system, graphCut_value, referenceSurgery_eq_capture hm.2.2.1] using
        M.surgery_bound x.reference x.clean (playerStone p) s t hm.1 hm.2.1

omit [LinearOrder V] in
private theorem no_mixed {G : SimpleGraph V} {a : Position V}
    (hn : ¬ ∃ s t, Legal G a .x s t) {u v : V} (h : (occupiedGraph G a.occupied).Adj u v) :
    a.color u = a.color v := by
  cases hu : a.color u <;> cases hv : a.color v
  · rfl
  · exact (hn ⟨u,v,h.2.1,h.2.2,h.1,hu,hv⟩).elim
  · exact (hn ⟨v,u,h.2.2,h.2.1,h.1.symm,hv,hu⟩).elim
  · rfl

private theorem terminal_system {C : ℕ} (hC : 3 ≤ C) (x : M.State)
    (hconn : OccupiedConnected G x.actual.occupied)
    (hmark : ∃ v, MarkCenter G H x.actual x.reference v)
    (hn : ¬ ∃ s t, Legal G x.actual .x s t) :
    Within (C * (M.system G).charge x) ((M.system G).reference x).value
      ((M.system G).actual x).value := by
  have hmono (u v : V) (he : (occupiedGraph G x.actual.occupied).Adj u v) :
      x.actual.color u = x.actual.color v := no_mixed hn he
  have hcard : x.actual.occupied.card ≤ (M.system G).charge x :=
    card_covered_le_editCharge fun v hv =>
      covered_of_monochrome x.occupied_eq (M.no_long_run _ x.clean) hconn hmark hmono hv
  have hn' (p : Stone) (s t : V) : ¬ Legal G x.actual p s t := by
    intro hm
    cases p
    · exact hn ⟨s,t,hm⟩
    · exact hn ⟨t,s,hm.other⟩
  simp only [system, graphCut_value, value_eq_zero_of_no_capture hn']
  have hb := graph_value_bound H x.reference
  have hcoef : 3 * x.reference.occupied.card ≤ C * (M.system G).charge x := by
    rw [← x.occupied_eq]
    exact Nat.mul_le_mul hC hcard
  have hh := hb.mono hcoef
  constructor
  · exact sub_nonpos.mpr (by simpa only [zero_add, system] using hh.2)
  · apply neg_le_iff_add_nonneg.mp
    simpa only [zero_sub, system] using hh.1

private theorem system_laws (hedge : H ≤ G) (hL : 0 < L) {C : ℕ} (hC : 3 ≤ C) :
    (M.system G).Laws E C := by
  refine ⟨?_, ?_, ?_⟩
  · intro p x g
    simp only [system, graphCut_options, graphCut_value, mem_options]
    constructor
    · rintro ⟨s,t,hm,rfl⟩
      exact ⟨x.play M p s t hm, ⟨s,t,hm,rfl⟩, rfl⟩
    · rintro ⟨_,⟨s,t,hm,rfl⟩,rfl⟩
      exact ⟨s,t,hm,rfl⟩
  · rintro p x _ ⟨s,t,hm,rfl⟩
    exact ⟨capture_card_lt hm, (editCharge_capture hm).1⟩
  · intro x
    by_cases hmark : ∃ v, MarkCenter G H x.actual x.reference v
    · by_cases hconn : OccupiedConnected G x.actual.occupied
      · by_cases hmix : ∃ s t, Legal G x.actual .x s t
        · exact Or.inr (Or.inr (M.active_system hedge hL x hconn hmark hmix))
        · exact Or.inl (M.terminal_system hC x hconn hmark hmix)
      · exact Or.inr (Or.inl (M.split_system hedge x hconn))
    · left
      simp only [system, graphCut_value, M.value_of_no_mark hedge x hmark]
      exact (Within.refl _).mono (Nat.zero_le _)

/-- Adding edges and changing colors costs at most C copies of up per unit of edit
charge. The reference family supplies only the bound for one surgery and the
absence of long monochromatic runs. -/
theorem graph_edit_stability (hedge : H ≤ G) (hL : 0 < L) {C : ℕ}
    (hEC : 2 * E ≤ C) (hC : E + 3 ≤ C) {a b : Position V} (hocc : a.occupied = b.occupied)
    (hclean : M.clean b) :
    Within (C * editCharge G H a.occupied L a.color b.color) (value H b) (value G a) := by
  have h := (M.system G).stability hEC hC (M.system_laws hedge hL (by omega))
    ⟨a,b,hocc,hclean⟩
  simpa only [system, graphCut_value] using h

end ReferenceModel
end Xxoxxo.Robust
end
