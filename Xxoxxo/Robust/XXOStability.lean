/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.NetworkRate
public import Xxoxxo.Robust.Original
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # Explicit robustness bounds for the xxo motif -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

private abbrev xxo : Word := [.x,.x,.o]

private theorem xxo_letter (i : ℕ) : backgroundLetter xxo i = pattern i := by
  have h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold backgroundLetter pattern
  change (xxo[i % 3]?).getD .x = _
  rcases h with h | h | h <;> rw [h] <;> decide

private theorem xxo_family (n : ℕ) (e : PathEnds xxo) :
    pathFamily xxo n e = family n ⟨e.phase,e.left,e.right⟩ := by
  unfold pathFamily family
  congr 1
  funext i
  simp only [PathEnds.color, Ends.color, xxo_letter]

/-- The xxo motif with its certified residual of four ups and a six-cell step of one up. -/
@[no_expose] def xxoMotif {P E : ℕ} (offset : ℕ) (hP : 3 ≤ P) (hE : 13 ≤ E) :
    PathMotif P E where
  word := xxo
  black := by decide
  white := by decide
  offset := offset
  period_le := hP
  period := 6
  period_pos := by decide
  step := up
  residual := 4
  drift := 1
  step_bound := by
    unfold Within
    rw [one_nsmul, zero_add, zero_sub]
    exact ⟨(neg_nonpos.mpr up_pos.le).trans up_pos.le, le_rfl⟩
  residual_bound n e := by
    rw [xxo_family]
    exact residual_bounds n ⟨e.phase,e.left,e.right⟩
  error_le := hE

@[simp] theorem xxoMotif_color {P E : ℕ} (offset : ℕ) (hP : 3 ≤ P) (hE : 13 ≤ E)
    (i : ℕ) : (xxoMotif offset hP hE).color i = pattern (offset+i) := xxo_letter _

private theorem edgeMarks_self {V : Type} [LinearOrder V] (G : SimpleGraph V) (S : Finset V) :
    edgeMarks G G S = ∅ := by
  ext e
  simp

/-- Changing k occupied colors on a clean xxo path changes the value by at most 330k ups.
The reference endpoints can be chosen independently. -/
theorem xxo_position_color_stability {n : ℕ} (offset : ℕ) {a b : Position (Fin n)}
    (hocc : a.occupied = b.occupied)
    (hclean : InteriorColors (pathGraph n) (fun v => pattern (offset + v.val)) b) :
    Within (330 * (colorMarks a.occupied a.color b.color).card)
      (value (pathGraph n) b) (value (pathGraph n) a) := by
  let motif (_ : Unit) := xxoMotif (P := 3) (E := 13) offset le_rfl le_rfl
  have hc : InteriorColors (pathGraph n) (fun v : Fin n => (motif ()).color v.val) b := by
    exact fun i hi l hl r hr hL hR heL heR =>
      (hclean i hi l hl r hr hL hR heL heR).trans (xxoMotif_color _ _ _ _).symm
  have h := periodic_network_stability (C := 30) motif (fun _ => ())
    (le_refl (pathGraph n)) le_rfl (fun _ _ _ => rfl) (by decide) (by decide) hocc hc
  have hb := charge_le_of_ball_card (pathGraph n) (pathGraph n) a.occupied 5 11 a.color b.color
    (fun v _ => pathBall_card_le a.occupied 5 v)
  rw [edgeMarks_self, Finset.card_empty, Nat.mul_zero, Nat.add_zero] at hb
  exact h.mono (by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 30 hb)

/-- The fully occupied pure xxo background at a specified offset. -/
def xxoReference (n offset : ℕ) : Position (Fin n) :=
  ⟨Finset.univ, fun i => pattern (offset+i.val)⟩

/-- The pure xxo reference differs from its length-scaled increment by at most four ups. -/
theorem xxo_reference_residual (n offset : ℕ) :
    Within 4 ((n/6) • up) (value (pathGraph n) (xxoReference n offset)) := by
  let e : Ends := ⟨⟨(offset+1)%3, by omega⟩, pattern offset, pattern (offset+(n-1))⟩
  have hbound : 0 + (family n e).length ≤ n := by simp
  have he := value_path_interval (xxoReference n offset) (family n e) 0 hbound
    (fun i => by simp [xxoReference, i.isLt])
    (fun j hj => by
      have hj' : j < n := by simpa using hj
      have hcol := family_getElem? e hj'
      rw [List.getElem?_eq_getElem hj] at hcol
      rw [Option.some.inj hcol]
      change pattern (offset+(0+j)) = e.color j (n-1-j)
      by_cases hfirst : j=0
      · simp [Ends.color, hfirst, e]
      by_cases hlast : n-1-j=0
      · have hidx : j=n-1 := by omega
        simp only [Nat.zero_add, Ends.color, ite_eq_right hfirst, ite_eq_left hlast]
        rw [hidx]
      simp only [Ends.color, ite_eq_right hfirst, ite_eq_right hlast, Nat.zero_add]
      change pattern (offset+j) = pattern ((offset+1)%3+(j-1))
      simp only [pattern, show (offset+j)%3 = ((offset+1)%3+(j-1))%3 by omega])
  rw [he, value_path]
  exact residual_bounds n e

/-- The number of occupied word positions different from an xxo background at the given offset. -/
def xxoColorChanges (w : Word) (offset : ℕ) : ℕ :=
  (colorMarks (pathPosition w).occupied (pathPosition w).color
    (xxoReference w.length offset).color).card

/-- The explicit color perturbation bound for a word compared to a pure xxo background. -/
theorem xxo_word_stability (w : Word) (offset : ℕ) :
    Within (330 * xxoColorChanges w offset)
      (value (pathGraph w.length) (xxoReference w.length offset)) (Xxoxxo.value w) := by
  rw [← value_path w]
  exact xxo_position_color_stability offset rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl)

private theorem nsmul_within {a b k : ℕ} (h₁ : a ≤ b + k) (h₂ : b ≤ a + k) :
    Within k (a • up) (b • up) := by
  refine ⟨sub_le_iff_le_add.mpr ?_, ?_⟩
  · simpa only [add_nsmul] using nsmul_up_strictMono.monotone h₁
  · simpa only [add_nsmul] using nsmul_up_strictMono.monotone h₂

private theorem decoration_changes_le (A B : Word) (t : ℕ) :
    xxoColorChanges (A ++ (repeatXXO t ++ B)) (3-A.length%3) ≤ A.length+B.length := by
  let w := A ++ (repeatXXO t ++ B)
  let offset := 3-A.length%3
  let c := colorMarks (pathPosition w).occupied (pathPosition w).color
    (xxoReference w.length offset).color
  let e : Fin w.length ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hlen : w.length=A.length+3*t+B.length := by simp [w, Nat.add_assoc]
  have hsub : c.map e ⊆ Finset.Ico 0 A.length ∪ Finset.Ico (A.length+3*t) w.length := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    change i.val ∈ _
    apply Finset.mem_union.mpr
    by_cases hl : i.val < A.length
    · exact Or.inl (Finset.mem_Ico.mpr ⟨Nat.zero_le _,hl⟩)
    by_cases hr : A.length+3*t ≤ i.val
    · exact Or.inr (Finset.mem_Ico.mpr ⟨hr,i.isLt⟩)
    have h := (mem_colorMarks.mp hi).2
    change w[i.val] ≠ pattern (offset+i.val) at h
    have hget : w[i.val]? = some (pattern (i.val-A.length)) := by
      change (A ++ (repeatXXO t ++ B))[i.val]? = _
      rw [List.getElem?_append_right (by omega)]
      rw [List.getElem?_append_left (by simp; omega), repeatXXO_getElem? (by omega)]
    rw [List.getElem?_eq_getElem i.isLt, Option.some.injEq] at hget
    have hp : pattern (i.val-A.length) = pattern (offset+i.val) := by
      simp only [pattern, show (i.val-A.length)%3 = (offset+i.val)%3 by dsimp [offset]; omega]
    exact (h (hget.trans hp)).elim
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Nat.card_Ico, Nat.card_Ico] at hc
  change c.card ≤ A.length+B.length
  omega

/-- Fixed end decorations preserve the xxo leading rate, with an explicit uniform error. -/
theorem decorated_xxo_bound (A B : Word) (t : ℕ) :
    let m := A.length + B.length
    Within (330*m+(m+5)/6+5) (((t+1)/2) • up) (Xxoxxo.value (A ++ (repeatXXO t ++ B))) := by
  let w := A ++ (repeatXXO t ++ B)
  let m := A.length+B.length
  let offset := 3-A.length%3
  have hlen : w.length = 3*t+m := by simp [w,m]; omega
  have hr : Within ((m+5)/6+1) (((t+1)/2) • up) ((w.length/6) • up) :=
    nsmul_within (by rw [hlen]; omega) (by rw [hlen]; omega)
  have hp := xxo_reference_residual w.length offset
  have h := (hr.trans hp).trans (xxo_word_stability w offset)
  exact h.mono (Nat.add_le_add_left
    (Nat.mul_le_mul_left 330 (decoration_changes_le A B t)) _ |>.trans_eq (by
      dsimp [m]
      omega))

open Filter

/-- A sublinear number of recolored stones preserves the xxo leading term
and gives an eventually positive value. -/
theorem xxo_sublinear_leading (w : ℕ → Word) (offset : ℕ → ℕ)
    (hsize : ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ (w n).length)
    (hchanges : Sublinear (fun n => xxoColorChanges (w n) (offset n)) (fun n => (w n).length)) :
    ∃ error : ℕ → ℕ, Sublinear error (fun n => (w n).length) ∧
      (∀ n, Within (error n) (((w n).length / 6) • up) (Xxoxxo.value (w n))) ∧
      ∀ᶠ n in atTop, 0 < Xxoxxo.value (w n) := by
  let error (n : ℕ) := 4 + 330 * xxoColorChanges (w n) (offset n)
  have hconst : Sublinear (fun _ => 1) (fun n => (w n).length) := by
    intro d _
    simpa only [Nat.mul_one] using hsize d
  have hsub : Sublinear error (fun n => (w n).length) := by
    simpa only [error, Nat.mul_one] using hconst.linear_combination hchanges 4 330
  have hall (n : ℕ) : Within (error n) (((w n).length / 6) • up) (Xxoxxo.value (w n)) :=
    (xxo_reference_residual (w n).length (offset n)).trans (xxo_word_stability (w n) (offset n))
  refine ⟨error, hsub, hall, ?_⟩
  filter_upwards [hsub 12 (by decide), hsize 12] with n herror hlong
  have hlt : error n < (w n).length / 6 := by omega
  exact (sub_pos.mpr (nsmul_up_strictMono hlt)).trans_le (hall n).1

end Xxoxxo.Robust
end
