/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.CapModel
import Xxoxxo.Decorated.Finite
import Xxoxxo.Certificate

/-! # Exact periods and values for Clobber with two-stone caps -/

public section

namespace Xxoxxo.Decorated

open Affine

private theorem normal_checked_shift (n : ℕ) (tag : CapLabel) (hlo : 34 ≤ n) (hhi : n < 74) :
    value (normalWord n tag) = value (normalWord (n - 6) tag) + up := by
  rcases tag with ⟨s, a, b⟩ | (⟨s, a, b⟩ | ⟨a, b⟩)
  · exact bounded_shift n ⟨s, a, b⟩ hlo (by omega)
  · simpa [normalWord, show 3 ≤ n by omega, show 3 ≤ n - 6 by omega] using
      one_capped_shift_checks n s a b hlo hhi
  · by_cases hmod : n % 3 = 1
    · simpa [normalWord, show 4 ≤ n by omega, show 4 ≤ n - 6 by omega,
        hmod, show (n - 6) % 3 = 1 by omega] using two_capped_shift_checks n a b hlo hhi hmod
    · simpa [normalWord, hmod, show ¬(n - 6) % 3 = 1 by omega] using
        bounded_shift n ⟨0, a, b⟩ hlo (by omega)

private theorem capped_checked_shift (n : ℕ) (shape : CapShape) (hlo : 34 ≤ n) (hhi : n < 74) :
    value (cappedWord (n, shape)) = value (cappedWord (n - 6, shape)) + up := by
  rcases shape with ⟨orientation, tag⟩
  cases orientation <;> simpa [cappedWord, value_reverse] using normal_checked_shift n tag hlo hhi

private theorem capped_checked_proposal (n : ℕ) (shape : CapShape) (hn : n < 74) :
    cappedProposal (cappedWord (n, shape)) = value (cappedWord (n, shape)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < 34
    · exact decoratedProposal_short (by simpa using hsmall)
    · have h := cappedProposal_step (n - 6) shape (by omega)
      rw [Nat.sub_add_cancel (by omega : 6 ≤ n), ih (n - 6) (by omega) (by omega)] at h
      exact h.trans (capped_checked_shift n shape (by omega) hn).symm

private def actualWitnesses (w : Word) : Prop :=
  (∃ l ∈ optionValues value w .x, value w ≤ l + 2 • up) ∧
    (∃ r ∈ optionValues value w .o, r + up ≤ value w + star)

private theorem actualWitnesses_reverse {w : Word} (h : actualWitnesses w) :
    actualWitnesses w.reverse := by
  have hmem (p : Stone) (g : Game.{0}) (hg : g ∈ optionValues value w p) :
      g ∈ optionValues value w.reverse p := by
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hg
    exact List.mem_map.mpr ⟨_, reverse_mem_fragments hp, by simp [value_reverse, add_comm]⟩
  obtain ⟨⟨l, hl, hL⟩, ⟨r, hr, hR⟩⟩ := h
  exact ⟨⟨l, hmem .x l hl, by simpa only [value_reverse] using hL⟩,
    ⟨r, hmem .o r hr, by simpa only [value_reverse] using hR⟩⟩

private theorem normal_checked_witnesses (n : ℕ) (tag : CapLabel)
    (hlo : 62 ≤ n) (hhi : n < 68) : actualWitnesses (normalWord n tag) := by
  rcases tag with ⟨s, a, b⟩ | (⟨s, a, b⟩ | ⟨a, b⟩)
  · exact bounded_witnesses n ⟨s, a, b⟩ hlo (by omega)
  · simpa [actualWitnesses, normalWord, show 3 ≤ n by omega] using
      one_capped_witness_checks n s a b hlo hhi
  · by_cases hmod : n % 3 = 1
    · simpa [actualWitnesses, normalWord, show 4 ≤ n by omega, hmod] using
        two_capped_witness_checks n a b hlo hhi hmod
    · simpa [actualWitnesses, normalWord, hmod] using bounded_witnesses n ⟨0, a, b⟩ hlo (by omega)

private theorem capped_checked_witnesses (n : ℕ) (shape : CapShape)
    (hlo : 62 ≤ n) (hhi : n < 68) : actualWitnesses (cappedWord (n, shape)) := by
  rcases shape with ⟨orientation, tag⟩
  cases orientation
  · exact normal_checked_witnesses n tag hlo hhi
  · exact actualWitnesses_reverse (normal_checked_witnesses n tag hlo hhi)

private noncomputable def twoUp : Cut := ⟨[0], [up + star]⟩

private theorem twoUp_value : twoUp.value = 2 • up := two_up_presentation.symm

private noncomputable def proposedCut (n : ℕ) (shape : CapShape) : Cut :=
  cappedFamily.system.cut (cappedProposal ∘ cappedFamily.word) (n, shape)

private theorem proposedCut_eq_actual (n : ℕ) (shape : CapShape) (hn : n < 74) :
    proposedCut n shape = WordFamily.moveCut value (cappedWord (n, shape)) := by
  unfold proposedCut
  rw [WordFamily.system_cut]
  unfold WordFamily.moveCut
  rw [WordFamily.optionValues_eq cappedFamily (n, shape) .x cappedProposal
      (fun m hm e => capped_checked_proposal m e (hm.trans hn)),
    WordFamily.optionValues_eq cappedFamily (n, shape) .o cappedProposal
      (fun m hm e => capped_checked_proposal m e (hm.trans hn))]
  rfl

private theorem proposedCut_value (n : ℕ) (shape : CapShape) (hn : n < 74) :
    (proposedCut n shape).value = cappedProposal (cappedWord (n, shape)) := by
  rw [proposedCut_eq_actual n shape hn, capped_checked_proposal n shape hn]
  exact (value_eq_gameFromOptions _).symm

private theorem proposedCut_first_witnesses (n : ℕ) (shape : CapShape)
    (hlo : 62 ≤ n) (hhi : n < 68) :
    (proposedCut n shape).LowerWitness twoUp ∧ (proposedCut n shape).UpperWitness twoUp := by
  have hQ := proposedCut_eq_actual n shape (by omega)
  have hval : (proposedCut n shape).value = value (cappedWord (n, shape)) := by
    rw [proposedCut_value n shape (by omega), capped_checked_proposal n shape (by omega)]
  obtain ⟨⟨l, hl, hL⟩, ⟨r, hr, hR⟩⟩ := capped_checked_witnesses n shape hlo hhi
  constructor
  · intro a ha
    obtain rfl : a = 0 := by simpa [twoUp] using ha
    refine ⟨l, by rw [hQ]; exact hl, ?_⟩
    rw [twoUp_value, hval, add_zero]
    exact hL
  · intro a ha
    obtain rfl : a = up + star := by simpa [twoUp] using ha
    refine ⟨r, by rw [hQ]; exact hr, ?_⟩
    rw [twoUp_value, hval]
    simpa [two_nsmul, add_assoc, add_left_comm, add_comm] using add_le_add_right hR up

private theorem transfer_witnesses {Q Q' K : Cut} {D : Game.{0}}
    (hc : Q'.SameOptions (Q.translate D)) (hv : Q'.value = Q.value + D)
    (hw : Q.LowerWitness K ∧ Q.UpperWitness K) :
    Q'.LowerWitness K ∧ Q'.UpperWitness K := by
  constructor
  · intro a ha
    obtain ⟨l, hl, hle⟩ := hw.1 a ha
    refine ⟨l + D, (hc .left _).mpr ?_, ?_⟩
    · exact List.mem_map_of_mem hl
    · rw [hv]
      simpa [add_assoc, add_comm, add_left_comm] using add_le_add_right hle D
  · intro a ha
    obtain ⟨r, hr, hre⟩ := hw.2 a ha
    refine ⟨r + D, (hc .right _).mpr ?_, ?_⟩
    · exact List.mem_map_of_mem hr
    · rw [hv]
      simpa [add_assoc, add_comm, add_left_comm] using add_le_add_right hre D

private theorem proposedCut_witnesses (n : ℕ) (shape : CapShape)
    (hlo : 62 ≤ n) (hhi : n < 74) :
    (proposedCut n shape).LowerWitness twoUp ∧ (proposedCut n shape).UpperWitness twoUp := by
  by_cases hsmall : n < 68
  · exact proposedCut_first_witnesses n shape hlo hsmall
  let m := n - 6
  have hm : 62 ≤ m := by dsimp [m]; omega
  have hmn : m + 6 = n := by dsimp [m]; omega
  have hc := cappedWindow.option_shift m shape hm
  change (proposedCut (m + 6) shape).SameOptions ((proposedCut m shape).translate up) at hc
  rw [hmn] at hc
  have hv : (proposedCut n shape).value = (proposedCut m shape).value + up := by
    rw [proposedCut_value n shape hhi, proposedCut_value m shape (by dsimp [m]; omega)]
    simpa only [hmn] using cappedProposal_step m shape (by omega)
  exact transfer_witnesses hc hv (proposedCut_first_witnesses m shape hm (by dsimp [m]; omega))

/-- The finite tests establish the affine assignment for every reachable capped shape. -/
theorem capped_family_exact (n : ℕ) (shape : CapShape) :
    cappedProposal (cappedWord (n, shape)) = value (cappedWord (n, shape)) :=
  cappedWindow.exact_value cappedFamily.system_actual cappedFamily.system_smaller
    twoUp 2 (by decide) twoUp_value capped_checked_proposal proposedCut_witnesses (n, shape)

/-- Every capped shape gains up under a six-cell extension from length 28 onward. -/
theorem capped_family_periodicity (n : ℕ) (shape : CapShape) (hn : 28 ≤ n) :
    value (cappedWord (n + 6, shape)) = value (cappedWord (n, shape)) + up := by
  simpa only [capped_family_exact] using cappedProposal_step n shape hn

/-- The periodic shift holds when only one monochromatic cap survives. -/
theorem one_capped_periodicity (n : ℕ) (s : Bool) (a b : Stone) (hn : 28 ≤ n) :
    value (oneCapped (n + 6) s a b) = value (oneCapped n s a b) + up := by
  simpa [cappedWord, normalWord, show 3 ≤ n by omega, show 3 ≤ n + 6 by omega] using
    capped_family_periodicity n (false, .inr (.inl (s, a, b))) hn

/-- The periodic shift holds when both monochromatic caps survive. -/
theorem two_capped_periodicity (n : ℕ) (a b : Stone) (hn : 28 ≤ n) (hm : n % 3 = 1) :
    value (twoCapped (n + 6) a b) = value (twoCapped n a b) + up := by
  simpa [cappedWord, normalWord, show 4 ≤ n by omega, show 4 ≤ n + 6 by omega,
    hm, show (n + 6) % 3 = 1 by omega] using
    capped_family_periodicity n (false, .inr (.inr (a, b))) hn

/-- All four rows in the two-capped coefficient table hold for every number of blocks. -/
theorem capped_repeat_value (t : ℕ) (a b : Stone) :
    value (cappedRepeat t a b) = cappedCoefficient t a b • up := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < 24
    · exact capped_repeat_checks t a b ht
    let s := t - 2
    have hlen : 3 * s + 4 + 6 = 3 * t + 4 := by dsimp [s]; omega
    have hstep := two_capped_periodicity (3 * s + 4) a b (by dsimp [s]; omega) (by omega)
    rw [hlen, ← cappedRepeat_eq_twoCapped, ← cappedRepeat_eq_twoCapped] at hstep
    have hcoef : cappedCoefficient t a b = cappedCoefficient s a b + 1 := by
      by_cases hb : b = .x
      · simp [cappedCoefficient, hb, show (t + 1) / 2 = (s + 1) / 2 + 1 by dsimp [s]; omega]
      · have h₁ : ¬t < 4 := by omega
        have h₂ : ¬s < 4 := by dsimp [s]; omega
        simp [cappedCoefficient, hb, h₁, h₂, show t / 2 = s / 2 + 1 by dsimp [s]; omega]
    rw [hstep, ih s (by dsimp [s]; omega), hcoef, add_nsmul, one_nsmul]

/-- Two black caps give the coefficient `⌈t/2⌉`. -/
theorem xx_capped_xx (t : ℕ) : value (cappedRepeat t .x .x) = ((t + 1) / 2) • up := by
  simpa [cappedCoefficient] using capped_repeat_value t .x .x

/-- The black left and white right caps give the coefficient `⌊t/2⌋`. -/
theorem xx_capped_oo (t : ℕ) : value (cappedRepeat t .x .o) = (t / 2) • up := by
  simpa [cappedCoefficient] using capped_repeat_value t .x .o

/-- The white left and black right caps give the coefficient `⌈t/2⌉`. -/
theorem oo_capped_xx (t : ℕ) : value (cappedRepeat t .o .x) = ((t + 1) / 2) • up := by
  simpa [cappedCoefficient] using capped_repeat_value t .o .x

/-- Two white caps give zero through three blocks, then the coefficient `⌊t/2⌋`. -/
theorem oo_capped_oo (t : ℕ) :
    value (cappedRepeat t .o .o) = (if t < 4 then 0 else t / 2) • up := by
  simpa [cappedCoefficient] using capped_repeat_value t .o .o

end Xxoxxo.Decorated

end
