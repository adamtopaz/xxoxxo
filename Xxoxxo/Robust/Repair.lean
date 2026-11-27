/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ChargeMove

/-! # Short repair moves near graph edits -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open SimpleGraph

variable {V : Type} [LinearOrder V]

/-- A vertex at which the coloring changed, or an endpoint of an added edge. -/
def MarkCenter (G H : SimpleGraph V) (a b : Position V) (v : V) : Prop :=
  Sum.inl v ∈ editMarks G H a.occupied a.color b.color ∨
    ∃ e : V × V, Sum.inr e ∈ editMarks G H a.occupied a.color b.color ∧
      (e.1 = v ∨ e.2 = v)

/-- An occupied vertex is covered when some mark region contains it. -/
def Covered (G H : SimpleGraph V) (a b : Position V) (L : ℕ) (v : V) : Prop :=
  ∃ m ∈ editMarks G H a.occupied a.color b.color, v ∈ markRegion G a.occupied L m

theorem MarkCenter.mem {G H : SimpleGraph V} {a b : Position V} {v : V}
    (h : MarkCenter G H a b v) : v ∈ a.occupied := by
  rcases h with h | ⟨e,h,hv | hv⟩
  · exact (inl_mem_editMarks.mp h).1
  · exact hv ▸ (inr_mem_editMarks.mp h).1.1
  · exact hv ▸ (inr_mem_editMarks.mp h).1.2

theorem MarkCenter.covered {G H : SimpleGraph V} {a b : Position V} {u v : V} {L : ℕ}
    (h : MarkCenter G H a b u) (hv : v ∈ markBall G a.occupied L u) :
    Covered G H a b L v := by
  rcases h with h | ⟨e,h,hu | hu⟩
  · exact ⟨.inl u, h, hv⟩
  · exact ⟨.inr e, h, mem_markRegion_inr.mpr (Or.inl (hu.symm ▸ hv))⟩
  · exact ⟨.inr e, h, mem_markRegion_inr.mpr (Or.inr (hu.symm ▸ hv))⟩

theorem markCenter_of_mark_nonempty {G H : SimpleGraph V} {a b : Position V}
    (h : (editMarks G H a.occupied a.color b.color).Nonempty) :
    ∃ v, MarkCenter G H a b v := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | inl v => exact ⟨v, Or.inl hm⟩
  | inr e => exact ⟨e.1, Or.inr ⟨e, hm, Or.inl rfl⟩⟩

theorem added_edge_center {G H : SimpleGraph V} {a b : Position V} {u v : V}
    (he : (occupiedGraph G a.occupied).Adj u v) (hn : ¬ H.Adj u v) :
    MarkCenter G H a b u := by
  right
  obtain hu | hv := lt_or_gt_of_ne he.1.ne
  · exact ⟨(u,v), inr_mem_editMarks.mpr ⟨⟨he.2.1,he.2.2⟩, hu, he.1, hn⟩, Or.inl rfl⟩
  · exact ⟨(v,u), inr_mem_editMarks.mpr ⟨⟨he.2.2,he.2.1⟩, hv, he.1.symm,
      fun hh => hn hh.symm⟩, Or.inr rfl⟩

/-- Every sequence of L distinct consecutive occupied reference vertices
contains an edge with two different colors. -/
def NoLongRun (H : SimpleGraph V) (b : Position V) (L : ℕ) : Prop :=
  ∀ f : ℕ → V, Set.InjOn f {i | i < L} → (∀ i < L, f i ∈ b.occupied) →
    (∀ i, i + 1 < L → H.Adj (f i) (f (i+1))) →
    ∃ i, i + 1 < L ∧ b.color (f i) ≠ b.color (f (i+1))

/-- The graph is connected when restricted to occupied vertices. -/
def OccupiedConnected (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, (occupiedGraph G s).Reachable u v

omit [LinearOrder V] in
private theorem markBall_of_walk {G : SimpleGraph V} {S : Finset V} {L : ℕ} {u v : V}
    (hv : v ∈ S) (w : (occupiedGraph G S).Walk u v) (hw : w.length ≤ L) :
    v ∈ markBall G S L u :=
  mem_markBall.mpr ⟨hv, w.edist_le.trans (by exact_mod_cast hw)⟩

omit [LinearOrder V] in
private theorem walk_occupied {G : SimpleGraph V} {S : Finset V} {u v : V}
    (w : (occupiedGraph G S).Walk u v) (hu : u ∈ S) (i : ℕ) (hi : i ≤ w.length) :
    w.getVert i ∈ S := by
  cases i with
  | zero => simpa using hu
  | succ i => exact (w.adj_getVert_succ (i := i) (by omega)).2.2

private theorem exists_near_target {G H : SimpleGraph V} {a b : Position V} {L : ℕ}
    (hocc : a.occupied = b.occupied) (hrun : NoLongRun H b L)
    (hconn : OccupiedConnected G a.occupied) (hmark : ∃ v, MarkCenter G H a b v)
    (target : V → Prop) (hT : ∃ v ∈ a.occupied, target v)
    (hmono : ∀ u v, (occupiedGraph G a.occupied).Adj u v → ¬ target u → a.color u = a.color v) :
    ∃ v ∈ a.occupied, target v ∧ ∃ u, MarkCenter G H a b u ∧
      ∃ w : (occupiedGraph G a.occupied).Walk u v, w.length < L := by
  classical
  let D := occupiedGraph G a.occupied
  let Test (i : ℕ) := ∃ u v, MarkCenter G H a b u ∧ v ∈ a.occupied ∧ target v ∧
    ∃ w : D.Walk u v, w.IsPath ∧ w.length = i
  have hex : ∃ i, Test i := by
    obtain ⟨u,hu⟩ := hmark
    obtain ⟨v,hv,ht⟩ := hT
    obtain ⟨w⟩ := hconn u hu.mem v hv
    exact ⟨w.bypass.length, u, v, hu, hv, ht, w.bypass, w.bypass_isPath, rfl⟩
  obtain ⟨u,v,hu,hv,ht,w,hw,hd⟩ := Nat.find_spec hex
  have hmin {u v : V} (hu : MarkCenter G H a b u) (hv : v ∈ a.occupied) (ht : target v)
      (q : D.Walk u v) (hq : q.IsPath) : w.length ≤ q.length := by
    rw [hd]
    exact Nat.find_min' hex ⟨u,v,hu,hv,ht,q,hq,rfl⟩
  refine ⟨v,hv,ht,u,hu,w,?_⟩
  by_contra! hlong
  let start := w.length + 1 - L
  let f (i : ℕ) := w.getVert (start+i)
  have hstart : 0 < start := by omega
  have hidx (i : ℕ) (hi : i < L) : start+i ≤ w.length := by omega
  have hnoCenter (i : ℕ) (hi : i < L) : ¬ MarkCenter G H a b (f i) := by
    intro h
    have hh := hmin h hv ht (w.drop (start+i)) (hw.drop _)
    rw [Walk.drop_length] at hh
    have := hidx i hi
    omega
  have hfocc (i : ℕ) (hi : i < L) : f i ∈ a.occupied := walk_occupied w hu.mem _ (hidx i hi)
  have hfadj (i : ℕ) (hi : i+1 < L) : D.Adj (f i) (f (i+1)) := by
    simpa only [f, ← Nat.add_assoc] using w.adj_getVert_succ
      (i := start+i) (by have := hidx (i+1) hi; omega)
  have hnoTarget (i : ℕ) (hi : i+1 < L) : ¬ target (f i) := by
    intro h
    have hh := hmin hu (hfocc i (by omega)) h (w.take (start+i)) (hw.take _)
    rw [Walk.take_length, min_eq_left (hidx i (by omega))] at hh
    have := hidx (i+1) hi
    omega
  obtain ⟨i,hi,hneq⟩ := hrun f
    (fun j hj k hk he => by
      have he' := hw.getVert_injOn (hidx j hj) (hidx k hk) he
      omega)
    (fun j hj => hocc ▸ hfocc j hj)
    (fun j hj => by
      by_contra hn
      exact hnoCenter j (by omega) (added_edge_center (hfadj j hj) hn))
  have hsame (j : ℕ) (hj : j < L) : a.color (f j) = b.color (f j) := by
    by_contra hn
    exact hnoCenter j hj (Or.inl (inl_mem_editMarks.mpr ⟨hfocc j hj,hn⟩))
  rw [← hsame i (by omega), ← hsame (i+1) hi] at hneq
  exact hneq (hmono _ _ (hfadj i hi) (hnoTarget i hi))

/-- In a marked connected position with a bichromatic edge, both players have a
capture whose source is covered by a mark. -/
theorem repair_moves_exist {G H : SimpleGraph V} {a b : Position V} {L : ℕ}
    (hocc : a.occupied = b.occupied) (hrun : NoLongRun H b L)
    (hconn : OccupiedConnected G a.occupied) (hmark : ∃ v, MarkCenter G H a b v)
    (hmixed : ∃ u v, Legal G a .x u v) :
    ∀ p : Stone, ∃ s t, Legal G a p s t ∧ Covered G H a b L s := by
  let target (u : V) :=
    ∃ v, (occupiedGraph G a.occupied).Adj u v ∧ a.color u ≠ a.color v
  have hTarget : ∃ v ∈ a.occupied, target v := by
    obtain ⟨u,v,hm⟩ := hmixed
    refine ⟨u,hm.1,v,⟨hm.2.2.1,hm.1,hm.2.1⟩,?_⟩
    rw [hm.2.2.2.1, hm.2.2.2.2]
    decide
  obtain ⟨v,hv,⟨w,he,hne⟩,s,hs,q,hq⟩ := exists_near_target hocc hrun hconn hmark
    target hTarget (fun u v he hn => by_contra fun hh => hn ⟨v,he,hh⟩)
  have hvCover := hs.covered (markBall_of_walk hv q hq.le)
  have hwCover := hs.covered (markBall_of_walk he.2.2 (q.concat he) (by simpa using hq))
  have hh : Legal G a (a.color v) v w := by
    refine ⟨hv,he.2.2,he.1,rfl,?_⟩
    cases hh₁ : a.color v <;> cases hh₂ : a.color w <;> simp_all [Stone.other]
  intro p
  by_cases hp : p = a.color v
  · exact ⟨v,w,hp.symm ▸ hh,hvCover⟩
  · have hp' : p = (a.color v).other := by
      cases p <;> cases hc : a.color v <;> simp_all [Stone.other]
    exact ⟨w,v,hp'.symm ▸ hh.other,hwCover⟩

/-- In a monochromatic connected position with some edit, the mark regions
cover every occupied vertex. -/
theorem covered_of_monochrome {G H : SimpleGraph V} {a b : Position V} {L : ℕ}
    (hocc : a.occupied = b.occupied) (hrun : NoLongRun H b L)
    (hconn : OccupiedConnected G a.occupied) (hmark : ∃ v, MarkCenter G H a b v)
    (hmono : ∀ u v, (occupiedGraph G a.occupied).Adj u v → a.color u = a.color v)
    {v : V} (hv : v ∈ a.occupied) : Covered G H a b L v := by
  obtain ⟨_,h',rfl,u,hu,q,hq⟩ := exists_near_target hocc hrun hconn hmark
    (· = v) ⟨v,hv,rfl⟩ (fun u w he _ => hmono u w he)
  exact hu.covered (markBall_of_walk h' q hq.le)

end Xxoxxo.Robust
end
