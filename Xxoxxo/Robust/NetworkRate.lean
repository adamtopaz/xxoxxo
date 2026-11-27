/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Locality
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Leading values for lengthened periodic networks -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

variable {P E : ℕ} {I : Type}

/-- The length, motif and endpoint type of a reference component. -/
structure ReferencePiece (motifs : I → PathMotif P E) where
  /-- Its motif label. -/
  label : I
  /-- Number of vertices in this path. -/
  length : ℕ
  /-- Its interior phase and its two endpoint colors. -/
  ends : PathEnds (motifs label).word

namespace ReferencePiece

variable {motifs : I → PathMotif P E}

/-- The value of the reference component. -/
def actual (p : ReferencePiece motifs) : Game.{0} :=
  Xxoxxo.value (pathFamily (motifs p.label).word p.length p.ends)

/-- The main term from the quotient of the length by the affine step length. -/
def leading (p : ReferencePiece motifs) : Game.{0} :=
  (p.length / (motifs p.label).period) • (motifs p.label).step

/-- The total residual allowance of a list of reference paths. -/
def residualTotal (ps : List (ReferencePiece motifs)) : ℕ :=
  (ps.map fun p => (motifs p.label).residual).sum

theorem sum_residual (ps : List (ReferencePiece motifs)) :
    Within (residualTotal ps) ((ps.map leading).sum) ((ps.map actual).sum) := by
  induction ps with
  | nil => exact Within.refl 0
  | cons p ps ih =>
    exact ((motifs p.label).residual_bound p.length p.ends).add ih

theorem residualTotal_le (ps : List (ReferencePiece motifs)) :
    residualTotal ps ≤ E * ps.length := by
  induction ps with
  | nil => simp [residualTotal]
  | cons p ps ih =>
    have hh := (motifs p.label).error_le
    change (motifs p.label).residual + residualTotal ps ≤ E * (ps.length+1)
    rw [Nat.mul_succ]
    omega

end ReferencePiece

/-- The reference value is the sum of its clean path components. The outputs
also record their lengths, with no empty component. -/
theorem reference_pieces {n : ℕ} (motifs : I → PathMotif P E) (label : Fin n → I)
    {H : SimpleGraph (Fin n)} (hH : H ≤ pathGraph n)
    (hlabel : ∀ u v, H.Adj u v → label u = label v)
    (x : Position (Fin n))
    (hclean : InteriorColors H (fun v => (motifs (label v)).color v.val) x) :
    ∃ ps : List (ReferencePiece motifs),
      value H x = (ps.map ReferencePiece.actual).sum ∧
      (ps.map ReferencePiece.length).sum = x.occupied.card ∧
      ∀ p ∈ ps, 0 < p.length := by
  revert hclean
  induction x using (measure fun x : Position (Fin n) => x.occupied.card).wf.induction with
  | h x ih =>
    intro hclean
    by_cases h : x.occupied.Nonempty
    · obtain ⟨s,hs⟩ := h
      obtain ⟨A,B,lo,hi,sep,hsA,hA⟩ := path_component hH x hs
      have hsI := (hA.vertices s).mp hsA
      have hsubA : A ⊆ x.occupied := fun v hv => sep.cover ▸ Finset.mem_union_left _ hv
      have hsubB : B ⊆ x.occupied := fun v hv => sep.cover ▸ Finset.mem_union_right _ hv
      let xA := restrict x A
      let xB := restrict x B
      have hoccA : xA.occupied = A := Finset.inter_eq_right.mpr hsubA
      have hoccB : xB.occupied = B := Finset.inter_eq_right.mpr hsubB
      have hI : PathInterval H xA.occupied lo hi := hoccA.symm ▸ hA
      have hcoh (v : Fin n) (hv : v ∈ xA.occupied) : label v = label s :=
        interval_label hA label hlabel (hoccA ▸ hv) hsA
      obtain ⟨e,he⟩ := interval_family motifs label xA hI (by omega)
        (InteriorColors.restrict hclean A) (label s) hcoh
      have ht : xB.occupied.card < x.occupied.card := by
        rw [hoccB]
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubB, fun hB =>
          Finset.disjoint_left.mp sep.disjoint hsA (hB.symm ▸ hs)⟩
      obtain ⟨ps,hps,hlen,hpos⟩ := ih xB ht (InteriorColors.restrict hclean B)
      let p : ReferencePiece motifs := ⟨label s,hi-lo,e⟩
      have hv : value H xA = p.actual := by
        rw [hI.value_word hH (by omega), he]
        rfl
      refine ⟨p :: ps, ?_, ?_, ?_⟩
      · rw [value_eq_add_restrict H x A B sep.cover sep.disjoint sep.no_edges]
        change value H xA + value H xB = p.actual + (ps.map ReferencePiece.actual).sum
        rw [hv,hps]
      · change hi-lo + (ps.map ReferencePiece.length).sum = x.occupied.card
        rw [hlen,hoccB,← hA.card,← Finset.card_union_of_disjoint sep.disjoint,sep.cover]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · change 0 < hi-lo
          omega
        · exact hpos q hq
    · have he : x.occupied = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hv : value H x = 0 := value_eq_zero_of_no_capture (fun _ _ _ hm => h ⟨_,hm.1⟩)
      refine ⟨[],hv,?_,by simp⟩
      simp [he]

open scoped Classical in
/-- The error from the sum of the affine increments is bounded by the edit count
and the number of reference paths. This bound also applies when the paths have different motifs. -/
theorem network_increment_estimate {n C : ℕ} (motifs : I → PathMotif P E) (label : Fin n → I)
    {G H : SimpleGraph (Fin n)} (hH : H ≤ pathGraph n) (hG : H ≤ G)
    (hlabel : ∀ u v, H.Adj u v → label u = label v)
    (hE : 2 * E ≤ C) (hC : E + 3 ≤ C) {a b : Position (Fin n)} (hocc : a.occupied = b.occupied)
    (hclean : InteriorColors H (fun v => (motifs (label v)).color v.val) b)
    (Δ : ℕ) (hdeg : ∀ v ∈ a.occupied, (a.occupied.filter fun w => G.Adj v w).card ≤ Δ)
    (ps : List (ReferencePiece motifs)) (href : value H b = (ps.map ReferencePiece.actual).sum) :
    Within (E * ps.length + C * ((Δ+1)^(P+2) *
      ((colorMarks a.occupied a.color b.color).card + 2 * (edgeMarks G H a.occupied).card)))
      ((ps.map ReferencePiece.leading).sum) (value G a) := by
  have h₀ := (ReferencePiece.sum_residual ps).mono (ReferencePiece.residualTotal_le ps)
  rw [← href] at h₀
  exact h₀.trans (periodic_network_edit_count motifs label hH hG hlabel hE hC hocc hclean Δ hdeg)

open Filter

/-- An integer error count is sublinear in the size when it eventually lies
below the size divided by each positive integer. -/
def Sublinear (error size : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n in atTop, d * error n ≤ size n

/-- With fixed coefficients, two sublinear counts give a sublinear error. -/
theorem Sublinear.linear_combination {f g size : ℕ → ℕ} (hf : Sublinear f size)
    (hg : Sublinear g size) (a b : ℕ) : Sublinear (fun n => a*f n + b*g n) size := by
  intro d hd
  have hF := hf (2*d*(a+1)) (Nat.mul_pos (by omega) (by omega))
  have hG := hg (2*d*(b+1)) (Nat.mul_pos (by omega) (by omega))
  filter_upwards [hF,hG] with n hn hm
  have ha : 2*d*a*f n ≤ size n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))).trans hn
  have hb : 2*d*b*g n ≤ size n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))).trans hm
  rw [Nat.mul_add]
  rw [show 2*d*a*f n=2*(d*(a*f n)) by ac_rfl] at ha
  rw [show 2*d*b*g n=2*(d*(b*g n)) by ac_rfl] at hb
  omega

/-- An error linear in the number of paths and marks is sublinear whenever
both counts are sublinear in the occupied network size. -/
theorem sublinear_network_error {paths edits occupied : ℕ → ℕ}
    (hpaths : Sublinear paths occupied) (hedits : Sublinear edits occupied)
    (a b : ℕ) (actual leading : ℕ → Game.{0})
    (h : ∀ n, Within (a * paths n + b * edits n) (leading n) (actual n)) :
    ∃ error : ℕ → ℕ, Sublinear error occupied ∧ ∀ n, Within (error n) (leading n) (actual n) :=
  ⟨fun n => a * paths n + b * edits n, hpaths.linear_combination hedits a b, h⟩

end Xxoxxo.Robust
end
