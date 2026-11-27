/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Path
public import Xxoxxo.Affine.Window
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
def pathMoveCut (assign : Word → Game.{0}) (w : Word) : Cut :=
  ⟨optionValues assign w .x, optionValues assign w .o⟩

/-- The endpoint family is a length-indexed move system closed under capture. -/
private abbrev PathPosition (background : Word) := ℕ × PathEnds background

private def positionWord (x : PathPosition background) : Word :=
  pathFamily background x.1 x.2

private def playerStone : Player → Stone
  | .left => .x
  | .right => .o

private def fragmentTypes (x : PathPosition background) (p : Stone)
    (pair : {f // f ∈ fragments (positionWord x) p}) :
    {ab : PathEnds background × PathEnds background //
      pair.val.1 = pathFamily background pair.val.1.length ab.1 ∧
      pair.val.2 = pathFamily background pair.val.2.length ab.2} :=
  Classical.choice <| by
    obtain ⟨a, b, ha, hb⟩ := pathFamily_fragments pair.property
    exact ⟨⟨(a, b), ha, hb⟩⟩

private def pathMove (x : PathPosition background) (p : Stone)
    (pair : {f // f ∈ fragments (positionWord x) p}) : Move (PathPosition background) :=
  let types := (fragmentTypes x p pair).val
  ⟨[(pair.val.1.length, types.1), (pair.val.2.length, types.2)], 0⟩

private def pathSystem (background : Word) : MoveSystem (PathPosition background) where
  smaller y x := y.1 < x.1
  wellFounded := (measure (fun x : PathPosition background => x.1)).wf
  moves p x := (fragments (positionWord x) (playerStone p)).attach.map (pathMove x (playerStone p))
  move_smaller p x m hm y hy := by
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl, hr⟩ := fragment_lengths_lt pair.property
    simp only [positionWord, pathFamily_length] at hl hr
    simp only [pathMove, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hl
    · exact hr

private theorem pathMove_eval (x : PathPosition background) (p : Stone)
    (pair : {f // f ∈ fragments (positionWord x) p}) (assign : Word → Game.{0}) :
    (pathMove x p pair).eval (assign ∘ positionWord) = assign pair.val.1 + assign pair.val.2 := by
  obtain ⟨ha, hb⟩ := (fragmentTypes x p pair).property
  simp [Move.eval, pathMove, positionWord, ← ha, ← hb]

private theorem pathSystem_options (x : PathPosition background) (p : Player)
    (assign : Word → Game.{0}) :
    ((pathSystem background).cut (assign ∘ positionWord) x).options p =
      optionValues assign (positionWord x) (playerStone p) := by
  rw [MoveSystem.cut_options]
  change ((fragments (positionWord x) (playerStone p)).attach.map
    (pathMove x (playerStone p))).map _ = _
  rw [List.map_map]
  calc
    _ = (fragments (positionWord x) (playerStone p)).attach.map
        (fun pair => assign pair.val.1 + assign pair.val.2) := by
      apply List.map_congr_left
      intro pair _
      exact pathMove_eval x (playerStone p) pair assign
    _ = _ := List.attach_map_val (f := fun pair : Word × Word => assign pair.1 + assign pair.2)

private theorem pathSystem_cut (x : PathPosition background) (assign : Word → Game.{0}) :
    (pathSystem background).cut (assign ∘ positionWord) x =
      pathMoveCut assign (positionWord x) := by
  have hL := pathSystem_options x .left assign
  have hR := pathSystem_options x .right assign
  change Cut.left _ = _ at hL
  change Cut.right _ = _ at hR
  cases hcut : (pathSystem background).cut (assign ∘ positionWord) x with
  | mk l r =>
    rw [hcut] at hL hR
    exact congrArg₂ Cut.mk hL hR

private theorem pathSystem_actual (x : PathPosition background) :
    (value ∘ positionWord) x = ((pathSystem background).cut (value ∘ positionWord) x).value := by
  rw [pathSystem_cut]
  exact value_eq_gameFromOptions _

private def pathWindow (background : Word) {T d : ℕ} (D : Game.{0}) (hT : 2 ≤ T)
    (hd : 0 < d) (hPeriod : background.length ∣ d) :
    Window (pathSystem background) (pathProposal T d D ∘ positionWord) where
  threshold := 2 * T + d
  period := d
  period_pos := hd
  step := D
  label_shift n ends hn := pathProposal_step hT hd (by omega) ends D
  option_shift n ends hn := by
    intro p g
    rw [Cut.options_translate, pathSystem_options, pathSystem_options, List.mem_map]
    exact (pathOptions_family_shift hT hPeriod hn _ D
      (fun _ e hm => pathProposal_step hT hd hm e D) ends (playerStone p) g).trans <| by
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
  refine W.lower pathSystem_actual K k hk hK ?_ ?_ ?_ (n, ends)
  · intro m e hm
    change m < 2 * T + d at hm
    change pathProposal T d D (pathFamily background m e) ≤ value (pathFamily background m e)
    by_cases hshort : m < T + d
    · rw [pathProposal_short (by simpa using hshort)]
    · exact hsmall m e (by omega) hm
  · intro m e hlo hhi
    rw [pathSystem_cut]
    exact (href m e hlo hhi).1
  · intro m e hlo hhi
    rw [pathSystem_cut]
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
  refine W.upper pathSystem_actual K k hk hK ?_ ?_ ?_ (n, ends)
  · intro m e hm
    change m < 2 * T + d at hm
    change value (pathFamily background m e) ≤ pathProposal T d D (pathFamily background m e)
    by_cases hshort : m < T + d
    · rw [pathProposal_short (by simpa using hshort)]
    · exact hsmall m e (by omega) hm
  · intro m e hlo hhi
    rw [pathSystem_cut]
    exact (href m e hlo hhi).1
  · intro m e hlo hhi
    rw [pathSystem_cut]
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
  refine W.exact_value pathSystem_actual (fun _ _ h => h) K k hk hK hfinite ?_ (n, ends)
  intro m e hlo hhi
  simp only [pathSystem_cut]
  change (pathMoveCut (pathProposal T d D) (pathFamily background m e)).LowerWitness K ∧
    (pathMoveCut (pathProposal T d D) (pathFamily background m e)).UpperWitness K
  unfold pathMoveCut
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
