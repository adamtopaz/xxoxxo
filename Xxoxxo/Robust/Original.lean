/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board
public import Xxoxxo.Robust.OriginalReflection
public import Xxoxxo.Affine.PathTest
import all Xxoxxo.Affine.PathTest
import Xxoxxo.Robust.Data.Original.Instances
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
meta import Xxoxxo.Certificate.CaseTactic

/-! # Original path periodicity using only boards of length at most 67 -/

namespace Xxoxxo.Robust

open Affine

private theorem shift_checks (n : ℕ) (e : Ends) (hlo : 34 ≤ n) (hhi : n < 68) :
    Xxoxxo.value (family n e) = Xxoxxo.value (family (n - 6) e) + up := by
  rcases e with ⟨s, a, b⟩
  interval_cases n <;> fin_cases s <;> cases a <;> cases b
  apply_finite_rows Xxoxxo.Robust.Data shift 34 68 3 1

private theorem four_touch_checks (n : ℕ) (e : Ends) (hlo : 62 ≤ n) (hhi : n < 68) :
    let w := family n e
    ∃ f : ComparisonTree, ComparisonTree.arena.value f = -Xxoxxo.value w ∧
      (actualWordCut w).left ≠ [] ∧
      ∀ F, ArenaReachable ComparisonTree.arena f F → ∀ q ∈
        (actualWordCut w).left ++ (actualWordCut w).right,
        ComparisonTree.FourPositive q (ComparisonTree.arena.value F) := by
  rcases e with ⟨s, a, b⟩
  interval_cases n <;> fin_cases s <;> cases a <;> cases b
  apply_finite_rows Xxoxxo.Robust.Data touch 62 68 3 1

private theorem translated_cut_checks (n : ℕ) (e : Ends) (hlo : 62 ≤ n) (hhi : n < 68)
    (m : ℕ) (hm : m ≤ 4) :
    ((actualWordCut (family n e)).translate (m • up)).value =
      Xxoxxo.value (family n e) + m • up := by
  interval_cases m
  · simp [Cut.translate_zero, actualWordCut_value]
  · rcases e with ⟨s, a, b⟩
    interval_cases n <;> fin_cases s <;> cases a <;> cases b
    apply_finite_rows Xxoxxo.Robust.Data translate1 62 68 3 1
  · rcases e with ⟨s, a, b⟩
    interval_cases n <;> fin_cases s <;> cases a <;> cases b
    apply_finite_rows Xxoxxo.Robust.Data translate2 62 68 3 1
  · rcases e with ⟨s, a, b⟩
    interval_cases n <;> fin_cases s <;> cases a <;> cases b
    apply_finite_rows Xxoxxo.Robust.Data translate3 62 68 3 1
  · rcases e with ⟨s, a, b⟩
    interval_cases n <;> fin_cases s <;> cases a <;> cases b
    apply_finite_rows Xxoxxo.Robust.Data translate4 62 68 3 1

private theorem base_checks (t : ℕ) (ht : t < 12) :
    Xxoxxo.value (repeatXXO t) = ((t + 1) / 2) • up := by
  interval_cases t
  apply_finite_rows Xxoxxo.Robust.Data base 0 12 0 1

/-- The normalized values on all endpoint seeds are within four ups. -/
public theorem residual_seed_bounds (n : ℕ) (e : Ends) (hlo : 2 ≤ n) (hhi : n ≤ 33) :
    (n / 6) • up - 4 • up ≤ Xxoxxo.value (family n e) ∧
      Xxoxxo.value (family n e) ≤ (n / 6) • up + 4 • up := by
  rcases e with ⟨s, a, b⟩
  interval_cases n <;> fin_cases s <;> cases a <;> cases b
  apply_finite_rows Xxoxxo.Robust.Data residual 2 34 3 1

/-- Four touches suffice for all stock sizes at the 72 reference cuts. -/
public theorem original_reference_translation (n : ℕ) (e : Ends)
    (hlo : 62 ≤ n) (hhi : n < 68) (m : ℕ) :
    ((actualWordCut (family n e)).translate (m • up)).value =
      Xxoxxo.value (family n e) + m • up := by
  obtain ⟨f, hf, hl, htouch⟩ := four_touch_checks n e hlo hhi
  have tested (j : ℕ) (hj : j ≤ 4) :
      ((actualWordCut (family n e)).translate (j • up)).value =
        -ComparisonTree.arena.value f + j • up := by
    rw [hf, neg_neg]
    exact translated_cut_checks n e hlo hhi j hj
  have h := translated_up_eq_of_positive_exits ComparisonTree.arena f
    (actualWordCut (family n e)) 4 hl htouch tested m
  rwa [hf, neg_neg] at h

/-- An exact option translation extends a finite base through one reference window. -/
public theorem exact_of_translated_references {α : Type} {M : MoveSystem (ℕ × α)}
    {C G : (ℕ × α) → Game.{0}} (W : Window M C) (actual : ∀ x, G x = (M.cut G x).value)
    (base : ∀ n a, n < W.threshold + W.period → C (n, a) = G (n, a))
    (compare : ∀ n a, W.threshold ≤ n → n < W.threshold + W.period → ∀ j : ℕ,
      ((M.cut C (n, a)).translate (j • W.step)).value = C (n, a) + j • W.step)
    (x : ℕ × α) : C x = G x := by
  induction x using M.wellFounded.induction with
  | h x ih =>
    rcases x with ⟨n, a⟩
    by_cases hsmall : n < W.threshold + W.period
    · exact base n a hsmall
    let r := W.threshold + (n - W.threshold) % W.period
    let j := (n - W.threshold) / W.period
    have hr : W.threshold ≤ r := by dsimp [r]; omega
    have hr' : r < W.threshold + W.period := by
      simpa [r] using Nat.mod_lt (n - W.threshold) W.period_pos
    have he : r + W.period * j = n := by
      have hm := Nat.mod_add_div (n - W.threshold) W.period
      dsimp [r, j]
      omega
    have hC := W.label_shift_mul r a hr j
    have hQ := (W.option_shift_mul r a hr j).value_eq
    rw [he] at hC hQ
    have hmono : (M.cut C (n, a)).value = (M.cut G (n, a)).value :=
      le_antisymm (M.cut_value_mono _ (fun y hy => (ih y hy).le))
        (M.cut_value_mono _ (fun y hy => (ih y hy).ge))
    exact hC.trans ((compare r a hr hr' j).symm.trans (hQ.symm.trans
      (hmono.trans (actual _).symm)))

private abbrev xxo : Word := [.x, .x, .o]

private theorem xxo_letter (i : ℕ) : backgroundLetter xxo i = pattern i := by
  have h := Nat.mod_lt i (by decide : 0 < 3)
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold backgroundLetter pattern
  change (xxo[i % 3]?).getD .x = _
  rcases hi with hi | hi | hi <;> rw [hi] <;> decide

private theorem xxo_family (n : ℕ) (e : PathEnds xxo) :
    pathFamily xxo n e = family n ⟨e.phase, e.left, e.right⟩ := by
  unfold pathFamily family
  congr 1
  funext i
  simp only [PathEnds.color, Ends.color, xxo_letter]

private theorem xxo_proposal_initial (n : ℕ) (ends : PathEnds xxo) (h : n < 68) :
    pathProposal 28 6 up (pathFamily xxo n ends) = Xxoxxo.value (pathFamily xxo n ends) := by
  apply pathProposal_eq_of_finite_shifts (by decide) (by decide) _ n ends h
  intro n e h₁ h₂
  rw [xxo_family, xxo_family]
  exact shift_checks n ⟨e.phase, e.left, e.right⟩ h₁ h₂

private theorem xxo_proposal_exact (n : ℕ) (ends : PathEnds xxo) :
    pathProposal 28 6 up (pathFamily xxo n ends) = Xxoxxo.value (pathFamily xxo n ends) := by
  let F := Affine.endpointFamily xxo
  let W := Affine.pathWindow xxo (T := 28) (d := 6) up (by decide) (by decide) (by decide)
  apply exact_of_translated_references W F.system_actual xxo_proposal_initial _ (n, ends)
  intro h e hlo hhi j
  have hhi' : h < 68 := hhi
  have hlo' : 62 ≤ h := hlo
  have hc : F.system.cut (pathProposal 28 6 up ∘ F.word) (h, e) =
      actualWordCut (pathFamily xxo h e) := by
    rw [WordFamily.system_cut]
    change WordFamily.moveCut (pathProposal 28 6 up) (F.word (h, e)) =
      actualWordCut (F.word (h, e))
    unfold WordFamily.moveCut actualWordCut
    rw [WordFamily.optionValues_eq F (h, e) .x (pathProposal 28 6 up)
        (fun m hm f => xxo_proposal_initial m f (hm.trans hhi')),
      WordFamily.optionValues_eq F (h, e) .o (pathProposal 28 6 up)
        (fun m hm f => xxo_proposal_initial m f (hm.trans hhi'))]
  rw [hc]
  change ((actualWordCut (pathFamily xxo h e)).translate (j • up)).value =
    pathProposal 28 6 up (pathFamily xxo h e) + j • up
  rw [xxo_proposal_initial h e hhi', xxo_family]
  exact original_reference_translation h ⟨e.phase, e.left, e.right⟩ hlo' hhi' j

/-- Every endpoint type gains one up after six more cells, from length 28. -/
public theorem endpoint_periodicity_four_touch (n : ℕ) (e : Ends) (hn : 28 ≤ n) :
    Xxoxxo.value (family (n + 6) e) = Xxoxxo.value (family n e) + up := by
  rcases e with ⟨s, a, b⟩
  have h := pathProposal_step (T := 28) (d := 6) (by decide) (by decide) hn
    (⟨s, a, b⟩ : PathEnds xxo) up
  simp only [xxo_proposal_exact] at h
  simpa only [xxo_family] using h

/-- The whole-block conjecture follows from the base values through eleven blocks. -/
public theorem xxoxxo_conjecture_four_touch (t : ℕ) :
    Xxoxxo.value (repeatXXO t) = ((t + 1) / 2) • up := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < 12
    · exact base_checks t ht
    have hlength : 3 * (t - 2) + 6 = 3 * t := by omega
    have hcount : (t + 1) / 2 = ((t - 2 + 1) / 2) + 1 := by omega
    have hstep : Xxoxxo.value (repeatXXO t) = Xxoxxo.value (repeatXXO (t - 2)) + up := by
      simpa only [← repeatXXO_eq_family (by omega : 0 < t - 2), hlength,
        ← repeatXXO_eq_family (by omega : 0 < t)] using
        endpoint_periodicity_four_touch (3 * (t - 2)) ⟨1, .x, .o⟩ (by omega)
    rw [hstep, ih (t - 2) (by omega), hcount, add_nsmul, one_nsmul]

/-- The certified residual estimate extends from the seeds to every endpoint length. -/
public theorem residual_bounds (n : ℕ) (e : Ends) :
    (n / 6) • up - 4 • up ≤ Xxoxxo.value (family n e) ∧
      Xxoxxo.value (family n e) ≤ (n / 6) • up + 4 • up := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n < 2
    · have hh : 0 ≤ (4 : ℕ) • up := nsmul_nonneg (Game.mk_lt_mk.mpr IGame.up_pos).le _
      rw [value_eq_zero_of_length_le_one (by simp [family_length]; omega),
        show n / 6 = 0 by omega]
      simpa using And.intro (neg_nonpos.mpr hh) hh
    by_cases hb : n ≤ 33
    · exact residual_seed_bounds n e (by omega) hb
    obtain ⟨lo, hi⟩ := ih (n - 6) (by omega)
    have hf := endpoint_periodicity_four_touch (n - 6) e (by omega)
    rw [Nat.sub_add_cancel (by omega : 6 ≤ n)] at hf
    have hn : n / 6 = (n - 6) / 6 + 1 := by omega
    rw [hf, hn, add_nsmul, one_nsmul]
    constructor
    · have h : ((n - 6) / 6) • up + up - 4 • up =
          (((n - 6) / 6) • up - 4 • up) + up := by abel
      rw [h]
      exact add_le_add lo le_rfl
    · have h : ((n - 6) / 6) • up + up + 4 • up =
          (((n - 6) / 6) • up + 4 • up) + up := by abel
      rw [h]
      exact add_le_add hi le_rfl

end Xxoxxo.Robust
