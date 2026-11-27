/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.XXOStability
public import Xxoxxo.Robust.JoinedPath
public import Xxoxxo.Affine.Applications
public import Xxoxxo.Affine.EvenRuns
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Different leading values at the same color density -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

private theorem xxxxoo_residual (n : ℕ) (e : PathEnds xxxxoo) :
    Within 144 0 (Xxoxxo.value (pathFamily xxxxoo n e)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 49
    · let w := pathFamily xxxxoo n e
      have hb := graph_value_bound (pathGraph w.length) (pathPosition w)
      rw [value_path] at hb
      have hc : (pathPosition w).occupied.card = n := by
        change (Finset.univ : Finset (Fin w.length)).card = n
        simp [w]
      rw [hc] at hb
      exact hb.mono (by omega)
    have he := xxxxoo_endpoint_periodicity (n-6) e (by omega)
    rw [show n-6+6=n by omega] at he
    rw [he]
    exact ih (n-6) (by omega)

private def xxxxooMotif (offset : ℕ) : PathMotif 6 432 where
  word := xxxxoo
  black := by decide
  white := by decide
  offset := offset
  period_le := by decide
  period := 6
  period_pos := by decide
  step := 0
  residual := 144
  drift := 0
  step_bound := Within.refl 0
  residual_bound n e := by simpa using xxxxoo_residual n e
  error_le := by decide

/-- Joining whole xxo and xxxxoo blocks changes their summed value by at most a fixed stock.
The bound holds uniformly for both block counts. -/
theorem mixed_motifs_value (a b : ℕ) :
    Within 29376 (((a+1)/2) • up) (Xxoxxo.value (repeatXXO a ++ repeatWord xxxxoo b)) := by
  let left := repeatXXO a
  let right := repeatWord xxxxoo b
  let w := left++right
  let k := left.length
  let x := pathPosition w
  let G := pathGraph w.length
  let H := cutPath w.length k
  let label (v : Fin w.length) := decide (v.val < k)
  let motif : Bool → PathMotif 6 432
    | true => xxoMotif 0 (by decide) (by decide)
    | false => xxxxooMotif (6-k%6)
  have hlabel (i j : Fin w.length) (he : H.Adj i j) : label i = label j := by
    have hh : i.val < k ↔ j.val < k := he.2
    by_cases hi : i.val < k
    · simp [label, hi, hh.mp hi]
    · have hj : k ≤ j.val := Nat.le_of_not_lt (fun h => hi (hh.mpr h))
      simp [label, hi, hj]
  have hcol (v : Fin w.length) : x.color v = (motif (label v)).color v.val := by
    by_cases h : v.val < k
    · have hv : v.val < 3*a := by simpa [k,left] using h
      have hc : w[v.val]? = some (pattern v.val) := by
        change (left++right)[v.val]? = _
        rw [List.getElem?_append_left h, repeatXXO_getElem? hv]
      rw [List.getElem?_eq_getElem v.isLt, Option.some.injEq] at hc
      change w[v.val] = _
      simpa [label,h,motif] using hc
    · have hk : k ≤ v.val := Nat.le_of_not_lt h
      have hv : v.val-k < xxxxoo.length*b := by
        have hlen : w.length=k+xxxxoo.length*b := by simp [w,right,k]
        have := v.isLt
        omega
      have hc : w[v.val]? = some (backgroundLetter xxxxoo (v.val-k)) := by
        change (left++right)[v.val]? = _
        rw [List.getElem?_append_right hk, repeatWord_getElem? hv]
      rw [List.getElem?_eq_getElem v.isLt, Option.some.injEq] at hc
      change w[v.val] = _
      have he : (v.val-k)%6 = (6-k%6+v.val)%6 := by omega
      simpa [label,h,motif,xxxxooMotif,PathMotif.color,backgroundLetter,he] using hc
  have hclean : InteriorColors H (fun v => (motif (label v)).color v.val) x :=
    fun v _ _ _ _ _ _ _ _ _ => hcol v
  have h := periodic_network_stability (C := 864) motif label
    (cutPath_le _ _) (cutPath_le _ _) hlabel (by decide) (by decide) rfl hclean
  have hcharge := charge_le_of_ball_card G H x.occupied 8 17 x.color x.color
    (fun v _ => pathBall_card_le _ _ v)
  have hmarks : colorMarks x.occupied x.color x.color = ∅ := by ext v; simp
  rw [hmarks, Finset.card_empty, Nat.zero_add] at hcharge
  have hcard := cutPath_edgeMarks_card w.length k x.occupied
  have hc : editCharge G H x.occupied 8 x.color x.color ≤ 34 := by
    change (edgeMarks G H x.occupied).card ≤ 1 at hcard
    omega
  have hw : value G x = Xxoxxo.value w := value_path w
  have href : value H x = ((a+1)/2) • up := by
    have hright : Xxoxxo.value right = 0 := value_evenRunWord 2 1 b
    change value (cutPath (left++right).length left.length) (pathPosition (left++right)) = _
    rw [value_cutPath_append left right, hright, add_zero]
    exact xxoxxo_conjecture_four_touch a
  rw [hw,href] at h
  exact h.mono (Nat.mul_le_mul_left 864 hc)

private theorem count_x_repeatXXO (t : ℕ) : (repeatXXO t).count .x = 2*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [repeatXXO_succ, List.count_append, ih]
    change 2+2*t=2*(t+1)
    omega

private theorem count_x_repeatWord (w : Word) (t : ℕ) :
    (repeatWord w t).count .x = w.count .x * t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [repeatWord_succ, List.count_append, ih, Nat.mul_succ, Nat.add_comm]

/-- Every concatenation of the two whole-block motifs has black density two thirds. -/
theorem mixed_motifs_density (a b : ℕ) :
    let w := repeatXXO a ++ repeatWord xxxxoo b
    3 * w.count .x = 2 * w.length := by
  dsimp only
  rw [List.count_append, count_x_repeatXXO, count_x_repeatWord, List.length_append,
    repeatXXO_length, repeatWord_length]
  change 3 * (2*a+4*b) = 2 * (3*a+6*b)
  omega

/-- For each j ≤ m there is a six-m-cell path of black density two thirds
whose value lies within a uniform error of j ups. -/
theorem mixed_motifs_select_rate (j m : ℕ) (hj : j ≤ m) :
    ∃ w : Word, w.length = 6*m ∧ 3 * w.count .x = 2 * w.length ∧
      Within 29376 (j • up) (Xxoxxo.value w) := by
  let w := repeatXXO (2*j) ++ repeatWord xxxxoo (m-j)
  refine ⟨w, ?_, mixed_motifs_density _ _, ?_⟩
  · simp only [w,List.length_append,repeatXXO_length,repeatWord_length]
    change 3*(2*j)+6*(m-j)=6*m
    omega
  · have h := mixed_motifs_value (2*j) (m-j)
    simpa only [show (2*j+1)/2=j by omega] using h

/-- Every fraction from zero to one is available at black density two thirds.
At length 6m, rounding the desired fraction down to whole blocks incurs the same uniform error. -/
theorem mixed_motifs_fraction (fraction : ℝ) (h : fraction ∈ Set.Icc 0 1) (m : ℕ) :
    ∃ w : Word, w.length = 6*m ∧ 3 * w.count .x = 2 * w.length ∧
      Within 29376 (⌊fraction * (m : ℝ)⌋₊ • up) (Xxoxxo.value w) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hb : fraction * (m : ℝ) ≤ (m : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h.2 hm
  exact mixed_motifs_select_rate _ m (Nat.floor_le_of_le hb)

end Xxoxxo.Robust
end
