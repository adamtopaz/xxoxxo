/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.PathNetworks
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Bounding the charge by the number of edits -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open SimpleGraph
open scoped BigOperators

variable {V : Type} {G H : SimpleGraph V} {S : Finset V} {u v : V} {L : ℕ}

private theorem walk_of_mem_markBall (h : v ∈ markBall G S L u) :
    ∃ w : (occupiedGraph G S).Walk u v, w.length ≤ L := by
  have hd := (mem_markBall.mp h).2
  have hfin : (occupiedGraph G S).edist u v ≠ ⊤ := by
    intro he
    simp [he] at hd
  obtain ⟨w,hw⟩ := exists_walk_of_edist_ne_top hfin
  exact ⟨w, by rw [← hw] at hd; exact_mod_cast hd⟩

private theorem index_distance {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (w : (occupiedGraph (pathGraph n) S).Walk u v) :
    u.val ≤ v.val+w.length ∧ v.val ≤ u.val+w.length := by
  induction w with
  | nil => simp
  | @cons u t v he w ih =>
    have h : u.val+1=t.val ∨ t.val+1=u.val := he.1
    change u.val ≤ v.val+(w.length+1) ∧ v.val ≤ u.val+(w.length+1)
    omega

/-- A radius-L ball on a path contains at most 2L+1 vertices. -/
theorem pathBall_card_le {n : ℕ} (S : Finset (Fin n)) (L : ℕ) (v : Fin n) :
    (markBall (pathGraph n) S L v).card ≤ 2 * L + 1 := by
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hsub : (markBall (pathGraph n) S L v).map e ⊆ Finset.Icc (v.val-L) (v.val+L) := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨w,hw⟩ := walk_of_mem_markBall hu
    have hd := index_distance w
    exact Finset.mem_Icc.mpr ⟨by change v.val-L ≤ u.val; omega, by change u.val ≤ v.val+L; omega⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at hc
  omega

private theorem card_markBall_zero (G : SimpleGraph V) (S : Finset V) (v : V) :
    (markBall G S 0 v).card ≤ 1 := by
  classical
  refine (Finset.card_le_card (show markBall G S 0 v ⊆ {v} from ?_)).trans_eq
    (Finset.card_singleton _)
  intro u hu
  have hd := (mem_markBall.mp hu).2
  have he : (occupiedGraph G S).edist v u = 0 := le_antisymm (by simpa using hd) (by simp)
  exact Finset.mem_singleton.mpr (edist_eq_zero_iff.mp he).symm

open scoped Classical in
/-- A uniform maximum occupied degree bounds all occupied ball sizes independently
of the size of the host graph. -/
theorem markBall_card_le_of_degree (G : SimpleGraph V) (S : Finset V) (Δ L : ℕ)
    (hdeg : ∀ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ Δ)
    (v : V) (hv : v ∈ S) :
    (markBall G S L v).card ≤ (Δ+1)^L := by
  classical
  induction L generalizing v with
  | zero => simpa only [pow_zero] using card_markBall_zero G S v
  | succ L ih =>
    let N := S.filter (fun w => w=v ∨ G.Adj v w)
    have hN : N.card ≤ Δ+1 := by
      have hsub : N ⊆ insert v (S.filter fun w => G.Adj v w) := by
        intro w hw
        obtain ⟨hw, he | ha⟩ := Finset.mem_filter.mp hw
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw,ha⟩))
      have : (insert v (S.filter fun w => G.Adj v w)).card ≤ Δ+1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg v hv) 1)
      exact (Finset.card_le_card hsub).trans this
    have hsub : markBall G S (L+1) v ⊆ N.biUnion (markBall G S L) := by
      intro u hu
      obtain ⟨w,hw⟩ := walk_of_mem_markBall hu
      cases w with
      | nil =>
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv,Or.inl rfl⟩,
          self_mem_markBall hv⟩
      | @cons _ t _ he q =>
        have hq : q.length ≤ L := by change q.length+1 ≤ L+1 at hw; omega
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨he.2.2,Or.inr he.1⟩, ?_⟩
        exact mem_markBall.mpr ⟨(mem_markBall.mp hu).1, q.edist_le.trans (by exact_mod_cast hq)⟩
    calc
      (markBall G S (L+1) v).card ≤ (N.biUnion (markBall G S L)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ N, (markBall G S L v).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ N, (Δ+1)^L := Finset.sum_le_sum fun w hw => ih w (Finset.mem_filter.mp hw).1
      _ = N.card * (Δ+1)^L := by simp
      _ ≤ (Δ+1) * (Δ+1)^L := Nat.mul_le_mul_right _ hN
      _ = (Δ+1)^(L+1) := by rw [pow_succ, Nat.mul_comm]

variable [LinearOrder V]

/-- If every occupied ball has at most B vertices, a color edit costs at most B
and an edge edit costs at most twice B. -/
theorem charge_le_of_ball_card (G H : SimpleGraph V) (S : Finset V) (L B : ℕ)
    (a b : V → Stone) (hball : ∀ v ∈ S, (markBall G S L v).card ≤ B) :
    editCharge G H S L a b ≤
      B * ((colorMarks S a b).card + 2 * (edgeMarks G H S).card) := by
  classical
  unfold editCharge editMarks
  rw [Finset.sum_disjSum, Nat.mul_add]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _ ∈ colorMarks S a b, B := Finset.sum_le_sum fun v hv =>
        hball v (mem_colorMarks.mp hv).1
      _ = B * (colorMarks S a b).card := by simp [Nat.mul_comm]
  · calc
      _ ≤ ∑ _ ∈ edgeMarks G H S, (B+B) := by
        apply Finset.sum_le_sum
        intro e he
        obtain ⟨hs, _⟩ := mem_edgeMarks.mp he
        change (markRegion G S L (.inr e)).card ≤ B+B
        have hsub : (markRegion G S L (.inr e)) =
            markBall G S L e.1 ∪ markBall G S L e.2 :=
          Finset.ext fun _ => mem_markRegion_inr.trans Finset.mem_union.symm
        rw [hsub]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hball _ hs.1) (hball _ hs.2))
      _ = B * (2 * (edgeMarks G H S).card) := by
        simp only [Finset.sum_const, smul_eq_mul]
        have he : B+B = B * 2 := by omega
        rw [he]
        ac_rfl

open scoped Classical in
/-- On a bounded-degree periodic network the loss is bounded linearly in the
number of changed colors and added edges. -/
theorem periodic_network_edit_count {n P E C : ℕ} {I : Type}
    (motif : I → PathMotif P E) (label : Fin n → I)
    {G H : SimpleGraph (Fin n)} (hH : H ≤ pathGraph n) (hG : H ≤ G)
    (hlabel : ∀ u v, H.Adj u v → label u = label v)
    (hE : 2 * E ≤ C) (hC : E + 3 ≤ C) {a b : Position (Fin n)} (hocc : a.occupied = b.occupied)
    (hclean : InteriorColors H (fun v => (motif (label v)).color v.val) b)
    (Δ : ℕ) (hdeg : ∀ v ∈ a.occupied, (a.occupied.filter fun w => G.Adj v w).card ≤ Δ) :
    Within (C * ((Δ+1)^(P+2) * ((colorMarks a.occupied a.color b.color).card +
      2 * (edgeMarks G H a.occupied).card))) (value H b) (value G a) :=
  (periodic_network_stability motif label hH hG hlabel hE hC hocc hclean).mono
    (Nat.mul_le_mul_left C (charge_le_of_ball_card G H a.occupied (P+2) ((Δ+1)^(P+2))
      a.color b.color (markBall_card_le_of_degree G a.occupied Δ _ hdeg)))

end Xxoxxo.Robust
end
