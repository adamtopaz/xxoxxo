/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.PathMotifs

/-! # Robustness for networks of periodic paths -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

variable {n : ℕ} {H : SimpleGraph (Fin n)} {I : Type} {P E : ℕ}

/-- The label is constant along a connected path interval. -/
theorem interval_label {S : Finset (Fin n)} {a b : ℕ} (hI : PathInterval H S a b)
    (label : Fin n → I) (hl : ∀ u v, H.Adj u v → label u = label v) {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S) : label i = label j := by
  have h₁ := (hI.vertices i).mp hi
  have h₂ := (hI.vertices j).mp hj
  have chain (k : ℕ) (hk : a+k < b) :
      label ⟨a+k, by have := hI.bound; omega⟩ = label ⟨a, by have := hI.bound; omega⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hbound := hI.bound
      let v : Fin n := ⟨a+k, by omega⟩
      let w : Fin n := ⟨a+k+1, by omega⟩
      have hv : v ∈ S := (hI.vertices _).mpr ⟨by dsimp [v]; omega, by dsimp [v]; omega⟩
      have hw : w ∈ S := (hI.vertices _).mpr ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩
      have he : (pathGraph n).Adj v w := Or.inl rfl
      exact (hl v w (hI.edges v hv w hw he)).symm.trans (ih (by omega))
  have hI' : i = ⟨a+(i.val-a), by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
  have hJ' : j = ⟨a+(j.val-a), by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
  have hci := chain (i.val-a) (by omega)
  have hcj := chain (j.val-a) (by omega)
  exact hI'.symm ▸ hJ'.symm ▸ hci.trans hcj.symm

/-- A clean, uniformly labeled interval has a phase and two endpoint colors. -/
theorem interval_family (motif : I → PathMotif P E) (label : Fin n → I)
    (x : Position (Fin n)) {a b : ℕ} (hI : PathInterval H x.occupied a b) (hab : a ≤ b)
    (hclean : InteriorColors H (fun v => (motif (label v)).color v.val) x)
    (i₀ : I) (hlabel : ∀ i ∈ x.occupied, label i = i₀) :
    ∃ ends : PathEnds (motif i₀).word,
      intervalWord x a b hI.bound = pathFamily (motif i₀).word (b-a) ends := by
  let m := motif i₀
  let ph : Fin m.word.length := ⟨(m.offset+a+1) % m.word.length, Nat.mod_lt _ m.word_length_pos⟩
  by_cases hempty : a=b
  · refine ⟨⟨ph,.x,.x⟩,?_⟩
    exact (List.eq_nil_iff_length_eq_zero.mpr
      (by rw [intervalWord_length]; omega)).trans
      (List.eq_nil_iff_length_eq_zero.mpr (by rw [pathFamily_length]; omega)).symm
  have hn := hI.bound
  let l : Fin n := ⟨a, by omega⟩
  let r : Fin n := ⟨b-1, by omega⟩
  let ends : PathEnds m.word := ⟨ph, x.color l, x.color r⟩
  refine ⟨ends,?_⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < b-a
  · have hi' : i < (intervalWord x a b hI.bound).length := by simpa using hi
    rw [List.getElem?_eq_getElem hi', intervalWord_getElem, pathFamily_getElem? _ hi]
    apply congrArg some
    unfold PathEnds.color
    by_cases hfirst : i=0
    · subst i
      rfl
    rw [ite_eq_right hfirst]
    by_cases hlast : b-a-1-i=0
    · rw [ite_eq_left hlast]
      have he : (⟨a+i, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [r]; omega)
      exact congrArg x.color he
    rw [ite_eq_right hlast]
    let v : Fin n := ⟨a+i, by omega⟩
    let vₗ : Fin n := ⟨a+i-1, by omega⟩
    let vᵣ : Fin n := ⟨a+i+1, by omega⟩
    have hv : v ∈ x.occupied :=
      (hI.vertices _).mpr ⟨by dsimp [v]; omega, by dsimp [v]; omega⟩
    have hl : vₗ ∈ x.occupied :=
      (hI.vertices _).mpr ⟨by dsimp [vₗ]; omega, by dsimp [vₗ]; omega⟩
    have hr : vᵣ ∈ x.occupied :=
      (hI.vertices _).mpr ⟨by dsimp [vᵣ]; omega, by dsimp [vᵣ]; omega⟩
    have h₁ : vₗ.val + 1 = v.val := by dsimp [vₗ,v]; omega
    have h₂ : v.val + 1 = vᵣ.val := rfl
    have hc := hclean v hv vₗ hl vᵣ hr h₁ h₂
      (hI.edges _ hl _ hv (Or.inl h₁)) (hI.edges _ hv _ hr (Or.inl h₂))
    change x.color v = (motif (label v)).color v.val at hc
    rw [hlabel _ hv] at hc
    change x.color v = backgroundLetter m.word ((m.offset+a+1)%m.word.length + (i-1))
    rw [hc]
    change backgroundLetter m.word (m.offset+(a+i)) = _
    simp only [backgroundLetter, Nat.mod_add_mod]
    rw [show m.offset + a + 1 + (i-1) = m.offset + (a+i) by omega]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]

private theorem interval_residual (motif : I → PathMotif P E) (label : Fin n → I)
    (hH : H ≤ pathGraph n) (x : Position (Fin n)) {a b : ℕ} (hI : PathInterval H x.occupied a b)
    (hab : a ≤ b) (hclean : InteriorColors H (fun v => (motif (label v)).color v.val) x)
    (i₀ : I) (hlabel : ∀ i ∈ x.occupied, label i = i₀) :
    Within (motif i₀).residual (((b-a) / (motif i₀).period) • (motif i₀).step) (value H x) := by
  obtain ⟨ends, heq⟩ := interval_family motif label x hI hab hclean i₀ hlabel
  rw [hI.value_word hH hab, heq]
  exact (motif i₀).residual_bound _ _

/-- A network of clean periodic paths satisfies the reference surgery and run hypotheses. -/
@[no_expose] def periodicNetworkModel (motif : I → PathMotif P E) (label : Fin n → I)
    (hH : H ≤ pathGraph n) (hlabel : ∀ u v, H.Adj u v → label u = label v) :
    ReferenceModel H (P+2) E := by
  let color (v : Fin n) := (motif (label v)).color v.val
  refine ⟨InteriorColors H color, fun _ hb S => InteriorColors.restrict hb S,
    fun _ hb p s t _ _ => hb.surgery hH p s t, ?_, motif_no_long_run motif label hH hlabel⟩
  intro x hx p s t hs _
  obtain ⟨Q⟩ := path_surgery_intervals hH x p s t hs
  have hpre : InteriorColors H color Q.before := by
    obtain ⟨S, hS⟩ := Q.part_before
    rw [hS]
    exact InteriorColors.restrict hx _
  have hsurg := hx.surgery hH p s t
  have hl : InteriorColors H color Q.left := by
    obtain ⟨S, hS⟩ := Q.part_left
    rw [hS]
    exact InteriorColors.restrict hsurg _
  have hr : InteriorColors H color Q.right := by
    obtain ⟨S, hS⟩ := Q.part_right
    rw [hS]
    exact InteriorColors.restrict hsurg _
  have hcoh (v : Fin n) (hv : v ∈ Q.before.occupied) : label v = label s :=
    interval_label Q.before_interval label hlabel hv
      ((Q.before_interval.vertices s).mpr Q.source)
  have hcohL (v : Fin n) (hv : v ∈ Q.left.occupied) : label v = label s := by
    obtain ⟨hlo,hhi⟩ := (Q.left_interval.vertices v).mp hv
    exact hcoh v ((Q.before_interval.vertices _).mpr ⟨hlo,hhi.trans Q.source.2⟩)
  have hcohR (v : Fin n) (hv : v ∈ Q.right.occupied) : label v = label s := by
    obtain ⟨hlo,hhi⟩ := (Q.right_interval.vertices v).mp hv
    exact hcoh v ((Q.before_interval.vertices _).mpr ⟨by have := Q.source.1; omega,hhi⟩)
  have hbefore := interval_residual motif label hH Q.before Q.before_interval
    (Q.source.1.trans Q.source.2.le) hpre (label s) hcoh
  have hleft := interval_residual motif label hH Q.left Q.left_interval Q.source.1 hl
    (label s) hcohL
  have hright := interval_residual motif label hH Q.right Q.right_interval Q.source.2 hr
    (label s) hcohR
  have he : Q.hi - Q.lo = (s.val-Q.lo) + 1 + (Q.hi-(s.val+1)) := by have := Q.source; omega
  rw [he] at hbefore
  let m := motif (label s)
  exact Q.within ((split_within_of_residual m.period_pos m.step_bound hbefore hleft hright).mono
    m.error_le)

/-- Periodic paths with arbitrary endpoint colors retain their sum up to a fixed number of
ups per unit of edit charge, after adding edges and changing colors. -/
theorem periodic_network_stability (motif : I → PathMotif P E) (label : Fin n → I)
    {G : SimpleGraph (Fin n)} (hH : H ≤ pathGraph n) (hG : H ≤ G)
    (hlabel : ∀ u v, H.Adj u v → label u = label v)
    {C : ℕ} (hE : 2 * E ≤ C) (hC : E + 3 ≤ C)
    {a b : Position (Fin n)} (hocc : a.occupied = b.occupied)
    (hclean : InteriorColors H (fun v => (motif (label v)).color v.val) b) :
    Within (C * editCharge G H a.occupied (P+2) a.color b.color) (value H b) (value G a) :=
  (periodicNetworkModel motif label hH hlabel).graph_edit_stability hG (by omega) hE hC hocc hclean

end Xxoxxo.Robust
end
