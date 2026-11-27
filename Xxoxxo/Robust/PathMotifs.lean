/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.PathSurgery
public import Xxoxxo.Affine.Background

/-! # Periodic reference paths with arbitrary endpoint colors -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

variable {n : ℕ} {H : SimpleGraph (Fin n)}

/-- One nonconstant periodic motif and its certified affine residual estimate. -/
structure PathMotif (maxPeriod maxError : ℕ) where
  /-- The repeated binary word. -/
  word : Word
  /-- A nonconstant motif contains both colors. -/
  black : .x ∈ word
  /-- A nonconstant motif contains both colors. -/
  white : .o ∈ word
  /-- The baseline orientation in absolute path coordinates. -/
  offset : ℕ
  /-- The length of the color period. -/
  period_le : word.length ≤ maxPeriod
  /-- The step length for the value estimate. -/
  period : ℕ
  /-- A value step has positive length. -/
  period_pos : 0 < period
  /-- The affine value increment. -/
  step : Game.{0}
  /-- A bound on the residual at every length, phase and endpoint. -/
  residual : ℕ
  /-- A bound on the step. -/
  drift : ℕ
  /-- The increment is bounded by the drift. -/
  step_bound : Within drift 0 step
  /-- Every clean interval has a bounded residual. -/
  residual_bound : ∀ l e, Within residual ((l / period) • step) (Xxoxxo.value (pathFamily word l e))
  /-- The uniform error allows three residuals and one increment. -/
  error_le : 3 * residual + drift ≤ maxError

namespace PathMotif

variable {P E : ℕ} (m : PathMotif P E)

theorem word_length_pos : 0 < m.word.length :=
  List.length_pos_iff.mpr (fun h => by simpa [h] using m.black)

/-- Color at an absolute coordinate in an unmodified interior. -/
def color (i : ℕ) : Stone := backgroundLetter m.word (m.offset+i)

private theorem background_exists {w : Word} {c : Stone} (hc : c ∈ w) (a : ℕ) :
    ∃ j < w.length, backgroundLetter w (a+j) = c := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
  have hd : 0 < w.length := Nat.zero_lt_of_lt i.isLt
  have ha := Nat.mod_lt a hd
  let j := (w.length + i.val - a % w.length) % w.length
  have hj : j < w.length := Nat.mod_lt _ hd
  have hmod : (a+j) % w.length = i.val := by
    rw [Nat.add_mod]
    change (a % w.length + (w.length + i.val - a % w.length) % w.length % w.length) %
      w.length = i.val
    rw [Nat.mod_mod, Nat.add_mod_mod, show a % w.length + (w.length + i.val - a % w.length) =
      w.length + i.val by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt i.isLt]
  exact ⟨j, hj, by
    rw [backgroundLetter, hmod, List.getElem?_eq_getElem i.isLt]
    exact hi⟩

/-- Every window of one period contains each color. -/
theorem color_occurs (a : ℕ) (p : Stone) : ∃ i < m.word.length, m.color (a+i) = p := by
  have hp : p ∈ m.word := by
    cases p
    · exact m.black
    · exact m.white
  obtain ⟨i, hi, hc⟩ := background_exists hp (m.offset+a)
  exact ⟨i,hi,by simpa only [color, Nat.add_assoc] using hc⟩

end PathMotif

/-- Only the endpoints of reference intervals are free to differ from the background. -/
def InteriorColors (H : SimpleGraph (Fin n)) (color : Fin n → Stone)
    (x : Position (Fin n)) : Prop :=
  ∀ i ∈ x.occupied, ∀ l ∈ x.occupied, ∀ r ∈ x.occupied,
    l.val+1=i.val → i.val+1=r.val → H.Adj l i → H.Adj i r → x.color i = color i

namespace InteriorColors

variable {color : Fin n → Stone} {x : Position (Fin n)}

theorem restrict (h : InteriorColors H color x) (S : Finset (Fin n)) :
    InteriorColors H color (restrict x S) :=
  fun i hi l hl r hr => h i (Finset.mem_inter.mp hi).1 l (Finset.mem_inter.mp hl).1 r
    (Finset.mem_inter.mp hr).1

theorem surgery (h : InteriorColors H color x) (hH : H ≤ pathGraph n) (p : Stone)
    (s t : Fin n) : InteriorColors H color (referenceSurgery H x p s t) := by
  classical
  intro v hv l hl r hr hL hR heL heR
  have hv' := Finset.mem_erase.mp hv
  have hl' := Finset.mem_erase.mp hl
  have hr' := Finset.mem_erase.mp hr
  have hcol := h v hv'.2 l hl'.2 r hr'.2 hL hR heL heR
  by_cases he : H.Adj s t
  · have hvt : v ≠ t := by
      intro hvt
      subst t
      have ha : s.val+1=v.val ∨ v.val+1=s.val := hH he
      rcases ha with ha | ha
      · exact hl'.1 (Fin.ext (by omega))
      · exact hr'.1 (Fin.ext (by omega))
    simpa only [referenceSurgery, ite_eq_left he, Function.update_of_ne hvt] using hcol
  · simpa only [referenceSurgery, ite_eq_right he] using hcol

end InteriorColors

private theorem unit_stride {f : ℕ → Fin n} {N : ℕ} (hN : 2 ≤ N)
    (hinj : Set.InjOn f {i | i < N})
    (hstep : ∀ i, i + 1 < N → (pathGraph n).Adj (f i) (f (i + 1))) :
    (∀ i < N, (f i).val = (f 0).val+i) ∨ (∀ i < N, (f i).val+i = (f 0).val) := by
  have hstep' (i : ℕ) (hi : i+1 < N) :
      (f i).val+1=(f (i+1)).val ∨ (f (i+1)).val+1=(f i).val := hstep i hi
  have hneq (i j : ℕ) (hi : i < N) (hj : j < N) (hne : i ≠ j) :
      (f i).val ≠ (f j).val := fun he => hne (hinj hi hj (Fin.ext he))
  rcases hstep' 0 (by omega) with h | h
  all_goals simp only [Nat.zero_add] at h
  · left
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hi' : i = 0 ∨ i = 1 ∨ ∃ j, i = j+2 := by
        by_cases h0 : i = 0
        · exact Or.inl h0
        by_cases h1 : i = 1
        · exact Or.inr (Or.inl h1)
        exact Or.inr (Or.inr ⟨i-2, by omega⟩)
      obtain rfl | rfl | ⟨j,rfl⟩ := hi'
      · omega
      · omega
      have h₁ := ih (j+1) (by omega) (by omega)
      have h₂ := ih j (by omega) (by omega)
      have h₃ : (f (j+1)).val+1=(f (j+2)).val ∨
          (f (j+2)).val+1=(f (j+1)).val := hstep' (j+1) (by omega)
      have h₄ := hneq j (j+2) (by omega) hi (by omega)
      omega
  · right
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hi' : i = 0 ∨ i = 1 ∨ ∃ j, i = j+2 := by
        by_cases h0 : i = 0
        · exact Or.inl h0
        by_cases h1 : i = 1
        · exact Or.inr (Or.inl h1)
        exact Or.inr (Or.inr ⟨i-2, by omega⟩)
      obtain rfl | rfl | ⟨j,rfl⟩ := hi'
      · omega
      · omega
      have h₁ := ih (j+1) (by omega) (by omega)
      have h₂ := ih j (by omega) (by omega)
      have h₃ : (f (j+1)).val+1=(f (j+2)).val ∨
          (f (j+2)).val+1=(f (j+1)).val := hstep' (j+1) (by omega)
      have h₄ := hneq j (j+2) (by omega) hi (by omega)
      omega

/-- Interior conformity to a nonconstant motif rules out a long monochromatic run. -/
theorem motif_no_long_run {I : Type} {P E : ℕ} (motif : I → PathMotif P E) (label : Fin n → I)
    (hH : H ≤ pathGraph n) (hlabel : ∀ i j, H.Adj i j → label i = label j)
    (x : Position (Fin n)) (hx : InteriorColors H (fun v => (motif (label v)).color v.val) x) :
    NoLongRun H x (P+2) := by
  intro f hinj hocc he
  by_contra! hmono
  have hs (i : ℕ) (hi : i+1 < P+2) : (pathGraph n).Adj (f i) (f (i+1)) := hH (he i hi)
  have hlabels (i : ℕ) (hi : i < P+2) : label (f i) = label (f 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hlabel _ _ (he i hi)).symm.trans (ih (by omega))
  have hcolors (i : ℕ) (hi : i < P+2) : x.color (f i) = x.color (f 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hmono i hi).symm.trans (ih (by omega))
  let m := motif (label (f 0))
  have hperiod := m.period_le
  rcases unit_stride (by omega) hinj hs with hinc | hdec
  · have hread (i : ℕ) (hi : i < P) :
        x.color (f (i+1)) = m.color ((f 0).val+1+i) := by
      have hm := hx (f (i+1)) (hocc _ (by omega)) (f i) (hocc _ (by omega))
        (f (i+2)) (hocc _ (by omega))
        (by rw [hinc i (by omega), hinc (i+1) (by omega)]; omega)
        (by rw [hinc (i+1) (by omega), hinc (i+2) (by omega)]; omega)
        (he i (by omega)) (he (i+1) (by omega))
      change x.color (f (i+1)) = (motif (label (f (i+1)))).color (f (i+1)).val at hm
      rw [hlabels (i+1) (by omega), hinc (i+1) (by omega)] at hm
      simpa only [m, Nat.add_comm i 1, Nat.add_assoc] using hm
    obtain ⟨i,hi,hx'⟩ := m.color_occurs ((f 0).val+1) .x
    obtain ⟨j,hj,ho'⟩ := m.color_occurs ((f 0).val+1) .o
    rw [← hread i (by omega), hcolors _ (by omega)] at hx'
    rw [← hread j (by omega), hcolors _ (by omega)] at ho'
    cases hx'.symm.trans ho'
  · let a := (f P).val
    have hread (i : ℕ) (hi : i < P) : x.color (f (P-i)) = m.color (a+i) := by
      have hae := hdec (P-i) (by omega)
      have hap := hdec (P-i+1) (by omega)
      have ham := hdec (P-i-1) (by omega)
      have haP := hdec P (by omega)
      have hE : P-i-1+1 = P-i := by omega
      have hA : H.Adj (f (P-i)) (f (P-i-1)) := by
        simpa only [hE] using (he (P-i-1) (by omega)).symm
      have hc := hx (f (P-i)) (hocc _ (by omega)) (f (P-i+1)) (hocc _ (by omega))
        (f (P-i-1)) (hocc _ (by omega)) (by omega) (by omega)
        (he (P-i) (by omega)).symm hA
      change x.color (f (P-i)) = (motif (label (f (P-i)))).color (f (P-i)).val at hc
      rw [hlabels (P-i) (by omega), show (f (P-i)).val = a+i by dsimp [a]; omega] at hc
      exact hc
    obtain ⟨i,hi,hx'⟩ := m.color_occurs a .x
    obtain ⟨j,hj,ho'⟩ := m.color_occurs a .o
    rw [← hread i (by omega), hcolors _ (by omega)] at hx'
    rw [← hread j (by omega), hcolors _ (by omega)] at ho'
    cases hx'.symm.trans ho'

end Xxoxxo.Robust
end
