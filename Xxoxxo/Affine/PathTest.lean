/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Path
public import Xxoxxo.Affine.WordSystem
import Mathlib.Data.Fintype.Prod

/-! # The affine comparison tests for path Clobber -/

@[expose] public noncomputable section

namespace Xxoxxo.Affine

variable {background : Word}

private def stoneCode : Stone → Bool
  | .x => false
  | .o => true

private theorem stoneCode_injective : Function.Injective stoneCode := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private local instance : Finite (PathEnds background) :=
  Finite.of_injective (fun e => (e.phase, stoneCode e.left, stoneCode e.right)) <| by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact PathEnds.ext h.1 (stoneCode_injective h.2.1) (stoneCode_injective h.2.2)


/-- The presentation obtained by assigning values to the two fragments of each move. -/
abbrev pathMoveCut := WordFamily.moveCut

private def endpointFamily (background : Word) : WordFamily (PathEnds background) where
  word x := pathFamily background x.1 x.2
  length_word x := pathFamily_length background x.1 x.2
  closed x _ _ hp := pathFamily_fragments (n := x.1) (ends := x.2) hp

private def pathWindow (background : Word) {T d : ℕ} (D : Game.{0}) (hT : 2 ≤ T)
    (hd : 0 < d) (hPeriod : background.length ∣ d) :
    Window (endpointFamily background).system
      (pathProposal T d D ∘ (endpointFamily background).word) where
  threshold := 2 * T + d
  period := d
  period_pos := hd
  step := D
  label_shift n ends hn := pathProposal_step hT hd (by omega) ends D
  option_shift n ends hn := by
    intro p g
    rw [Cut.options_translate, WordFamily.system_options, WordFamily.system_options, List.mem_map]
    exact (pathOptions_family_shift hT hPeriod hn _ D
      (fun _ e hm => pathProposal_step hT hd hm e D) ends (WordFamily.playerStone p) g).trans <| by
      simp only [eq_comm (a := g)]
      rfl

/-- Consecutive true-value shifts identify the proposal below a finite cutoff. -/
theorem pathProposal_eq_of_finite_shifts {T d B : ℕ} {D : Game.{0}} (hT : 2 ≤ T)
    (hd : 0 < d) (hshift : ∀ n (ends : PathEnds background), T + d ≤ n → n < B →
      value (pathFamily background n ends) = value (pathFamily background (n - d) ends) + D) :
    ∀ n (ends : PathEnds background), n < B →
      pathProposal T d D (pathFamily background n ends) = value (pathFamily background n ends) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ends hn
    by_cases hsmall : n < T + d
    · exact pathProposal_short (by simpa using hsmall)
    · have hstep := pathProposal_step hT hd (n := n - d) (by omega) ends D
      rw [Nat.sub_add_cancel (by omega : d ≤ n), ih (n - d) (by omega) ends (by omega)] at hstep
      exact hstep.trans (hshift n ends (by omega) hn).symm

/-- The one-sided path test uses the true-value bounds below the option threshold
and the proposed cuts and Left witnesses over the finite reference window. -/
theorem path_lower_of_checks {T d k : ℕ} {D : Game.{0}} (hT : 2 ≤ T) (hd : 0 < d)
    (hPeriod : background.length ∣ d) (K : Cut) (hk : 0 < k) (hK : K.value = k • D)
    (hsmall : ∀ n (ends : PathEnds background), T + d ≤ n → n < 2 * T + d →
      pathProposal T d D (pathFamily background n ends) ≤ value (pathFamily background n ends))
    (href : ∀ n (ends : PathEnds background), 2 * T + d ≤ n → n < 2 * T + d + d * k →
      pathProposal T d D (pathFamily background n ends) ≤
        pathCut T d D (pathFamily background n ends) ∧
      (pathMoveCut (pathProposal T d D) (pathFamily background n ends)).LowerWitness K)
    (n : ℕ) (ends : PathEnds background) :
    pathProposal T d D (pathFamily background n ends) ≤ value (pathFamily background n ends) := by
  let W := pathWindow background D hT hd hPeriod
  refine W.lower ((endpointFamily background).system_actual) K k hk hK ?_ ?_ ?_ (n, ends)
  · intro m e hm
    change m < 2 * T + d at hm
    change pathProposal T d D (pathFamily background m e) ≤ value (pathFamily background m e)
    by_cases hshort : m < T + d
    · rw [pathProposal_short (by simpa using hshort)]
    · exact hsmall m e (by omega) hm
  · intro m e hlo hhi
    rw [WordFamily.system_cut]
    exact (href m e hlo hhi).1
  · intro m e hlo hhi
    rw [WordFamily.system_cut]
    exact (href m e hlo hhi).2

/-- The upper path test uses true-value bounds below the option threshold
and the proposed cuts and Right witnesses over the finite reference window. -/
theorem path_upper_of_checks {T d k : ℕ} {D : Game.{0}} (hT : 2 ≤ T) (hd : 0 < d)
    (hPeriod : background.length ∣ d) (K : Cut) (hk : 0 < k) (hK : K.value = k • D)
    (hsmall : ∀ n (ends : PathEnds background), T + d ≤ n → n < 2 * T + d →
      value (pathFamily background n ends) ≤ pathProposal T d D (pathFamily background n ends))
    (href : ∀ n (ends : PathEnds background), 2 * T + d ≤ n → n < 2 * T + d + d * k →
      pathCut T d D (pathFamily background n ends) ≤
        pathProposal T d D (pathFamily background n ends) ∧
      (pathMoveCut (pathProposal T d D) (pathFamily background n ends)).UpperWitness K)
    (n : ℕ) (ends : PathEnds background) :
    value (pathFamily background n ends) ≤ pathProposal T d D (pathFamily background n ends) := by
  let W := pathWindow background D hT hd hPeriod
  refine W.upper ((endpointFamily background).system_actual) K k hk hK ?_ ?_ ?_ (n, ends)
  · intro m e hm
    change m < 2 * T + d at hm
    change value (pathFamily background m e) ≤ pathProposal T d D (pathFamily background m e)
    by_cases hshort : m < T + d
    · rw [pathProposal_short (by simpa using hshort)]
    · exact hsmall m e (by omega) hm
  · intro m e hlo hhi
    rw [WordFamily.system_cut]
    exact (href m e hlo hhi).1
  · intro m e hlo hhi
    rw [WordFamily.system_cut]
    exact (href m e hlo hhi).2

/-- The exact path test extends verified finite shifts using both witnesses. -/
theorem path_exact_of_checks {T d k : ℕ} {D : Game.{0}} (hT : 2 ≤ T) (hd : 0 < d)
    (hPeriod : background.length ∣ d) (K : Cut) (hk : 0 < k) (hK : K.value = k • D)
    (hshift : ∀ n (ends : PathEnds background), T + d ≤ n → n < 2 * T + d + d * k →
      value (pathFamily background n ends) = value (pathFamily background (n - d) ends) + D)
    (hwitness : ∀ n (ends : PathEnds background), 2 * T + d ≤ n → n < 2 * T + d + d * k →
      let Q := pathMoveCut value (pathFamily background n ends)
      Q.LowerWitness K ∧ Q.UpperWitness K)
    (n : ℕ) (ends : PathEnds background) :
    pathProposal T d D (pathFamily background n ends) = value (pathFamily background n ends) := by
  let W := pathWindow background D hT hd hPeriod
  have hfinite := pathProposal_eq_of_finite_shifts hT hd hshift
  refine W.exact_value (endpointFamily background).system_actual
    (endpointFamily background).system_smaller K k hk hK hfinite ?_ (n, ends)
  intro m e hlo hhi
  simp only [WordFamily.system_cut]
  change (pathMoveCut (pathProposal T d D) (pathFamily background m e)).LowerWitness K ∧
    (pathMoveCut (pathProposal T d D) (pathFamily background m e)).UpperWitness K
  unfold pathMoveCut WordFamily.moveCut
  rw [pathOptionValues_eq_value e .x _ (fun i hi tau => hfinite i tau (hi.trans hhi)),
    pathOptionValues_eq_value e .o _ (fun i hi tau => hfinite i tau (hi.trans hhi))]
  exact hwitness m e hlo hhi

/-- The exact tests prove the claimed periodic shift of the true value. -/
theorem path_period_of_checks {T d k : ℕ} {D : Game.{0}} (hT : 2 ≤ T) (hd : 0 < d)
    (hPeriod : background.length ∣ d) (K : Cut) (hk : 0 < k) (hK : K.value = k • D)
    (hshift : ∀ n (ends : PathEnds background), T + d ≤ n → n < 2 * T + d + d * k →
      value (pathFamily background n ends) = value (pathFamily background (n - d) ends) + D)
    (hwitness : ∀ n (ends : PathEnds background), 2 * T + d ≤ n → n < 2 * T + d + d * k →
      let Q := pathMoveCut value (pathFamily background n ends)
      Q.LowerWitness K ∧ Q.UpperWitness K)
    (n : ℕ) (ends : PathEnds background) (hn : T ≤ n) :
    value (pathFamily background (n + d) ends) = value (pathFamily background n ends) + D := by
  have hex := path_exact_of_checks hT hd hPeriod K hk hK hshift hwitness
  simpa only [hex] using pathProposal_step hT hd hn ends D

/-- A zero increment requires no witnesses. -/
theorem path_zero_period_of_checks {T d : ℕ} (hT : 2 ≤ T) (hd : 0 < d)
    (hPeriod : background.length ∣ d)
    (hshift : ∀ n (ends : PathEnds background), T + d ≤ n → n < 2 * T + d + d →
      value (pathFamily background n ends) = value (pathFamily background (n - d) ends))
    (n : ℕ) (ends : PathEnds background) (hn : T ≤ n) :
    value (pathFamily background (n + d) ends) = value (pathFamily background n ends) := by
  have h := path_period_of_checks hT hd hPeriod ⟨[], []⟩ (k := 1) (D := 0) (by decide)
    (by simp [Cut.value, ← zero_eq_gameFromOptions]) (by simpa using hshift)
    (by intro m e hlo hhi; simp [Cut.LowerWitness, Cut.UpperWitness]) n ends hn
  simpa using h

end Xxoxxo.Affine

end
