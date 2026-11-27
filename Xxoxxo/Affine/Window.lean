/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Comparison
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Finite windows for a length-indexed family

An assignment extends a block of seed values by adding a step game once per period.
When its cuts have the same shift rule above a threshold, a finite reference window of
width `period * k` permits a witness game worth `k` times the step game.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Affine

universe u

variable {TypeId : Type u}

/-- Keep the seed values up to `T + d` and extend the final `d` seeds by adding `D`. -/
def proposal (G : (ℕ × TypeId) → Game.{0}) (T d : ℕ) (D : Game.{0})
    (x : ℕ × TypeId) : Game.{0} :=
  if x.1 < T then G x else G (T + (x.1 - T) % d, x.2) + ((x.1 - T) / d) • D

theorem proposal_eq_of_lt {G : (ℕ × TypeId) → Game.{0}} {T d : ℕ} (D : Game.{0})
    (x : ℕ × TypeId) (h : x.1 < T + d) : proposal G T d D x = G x := by
  obtain ⟨n, τ⟩ := x
  change n < T + d at h
  by_cases hn : n < T
  · simp [proposal, hn]
  have hsub : n - T < d := by omega
  have hadd : T + (n - T) = n := by omega
  simp [proposal, hn, Nat.mod_eq_of_lt hsub, Nat.div_eq_of_lt hsub, hadd]

theorem proposal_shift {G : (ℕ × TypeId) → Game.{0}} {T d : ℕ} (hd : 0 < d) (D : Game.{0})
    (n : ℕ) (τ : TypeId) (hn : T ≤ n) :
    proposal G T d D (n + d, τ) = proposal G T d D (n, τ) + D := by
  have hsub : n + d - T = (n - T) + d := by omega
  have hshort : ¬n < T := by omega
  have hlong : ¬n + d < T := by omega
  simp [proposal, hshort, hlong, hsub, Nat.add_div_right _ hd, add_nsmul, one_nsmul, add_assoc]

/-- Finite actual shifts extend agreement with the proposal through `B + d`. -/
theorem proposal_eq_of_finite_shifts {G : (ℕ × TypeId) → Game.{0}} {T d B : ℕ}
    (hd : 0 < d) (D : Game.{0})
    (checked : ∀ n τ, T ≤ n → n < B → G (n + d, τ) = G (n, τ) + D)
    (n : ℕ) (τ : TypeId) (hn : n < B + d) : proposal G T d D (n, τ) = G (n, τ) := by
  induction n using Nat.strong_induction_on generalizing τ with
  | ind n ih =>
    by_cases hseed : n < T + d
    · exact proposal_eq_of_lt D (n, τ) hseed
    let m := n - d
    have hlen : m + d = n := by dsimp [m]; omega
    have hm : T ≤ m := by dsimp [m]; omega
    have hmB : m < B := by dsimp [m]; omega
    rw [← hlen, proposal_shift hd D m τ hm, ih m (by omega) τ (by omega), checked m τ hm hmB]

/-- An affine step for labels and evaluated options from a common length threshold. -/
structure Window (M : MoveSystem (ℕ × TypeId)) (C : (ℕ × TypeId) → Game.{0}) where
  threshold : ℕ
  period : ℕ
  period_pos : 0 < period
  step : Game.{0}
  label_shift : ∀ n τ, threshold ≤ n → C (n + period, τ) = C (n, τ) + step
  option_shift : ∀ n τ, threshold ≤ n →
    (M.cut C (n + period, τ)).SameOptions ((M.cut C (n, τ)).translate step)

namespace Window

variable {M : MoveSystem (ℕ × TypeId)} {C G : (ℕ × TypeId) → Game.{0}}

theorem label_shift_mul (W : Window M C) (n : ℕ) (τ : TypeId) (hn : W.threshold ≤ n) (j : ℕ) :
    C (n + W.period * j, τ) = C (n, τ) + j • W.step := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, W.label_shift _ τ (by omega), ih, succ_nsmul, add_assoc]

theorem option_shift_mul (W : Window M C) (n : ℕ) (τ : TypeId) (hn : W.threshold ≤ n) (j : ℕ) :
    (M.cut C (n + W.period * j, τ)).SameOptions ((M.cut C (n, τ)).translate (j • W.step)) := by
  induction j with
  | zero => simpa using Cut.SameOptions.refl (M.cut C (n, τ))
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, succ_nsmul, ← Cut.translate_add]
    exact (W.option_shift _ τ (by omega)).trans (ih.translate W.step)

/-- One complete block of reference lengths for the witness increment `K`. -/
def cover [Fintype TypeId] (W : Window M C) (K : Cut) (k E : ℕ) (hk : 0 < k)
    (hK : K.value = k • W.step) (hE : W.threshold ≤ E) : ReferenceCover C (M.cut C) where
  exceptions := (Finset.range E).product (Finset.univ : Finset TypeId)
  references := (Finset.Ico W.threshold (W.threshold + W.period * k)).product
    (Finset.univ : Finset TypeId)
  increments := fun _ ↦ [K]
  covariant := by
    rintro ⟨n, τ⟩ hn
    have hnE : E ≤ n := Nat.le_of_not_gt (by simpa using hn)
    let width := W.period * k
    have hwidth : 0 < width := Nat.mul_pos W.period_pos hk
    let b := W.threshold + (n - W.threshold) % width
    let j := (n - W.threshold) / width
    have hb : W.threshold ≤ b := by dsimp [b]; omega
    have hb' : b < W.threshold + W.period * k := by
      have hmod := Nat.mod_lt (n - W.threshold) hwidth
      exact Nat.add_lt_add_left hmod W.threshold
    have hlen : b + W.period * (j * k) = n := by
      have hdiv := Nat.mod_add_div (n - W.threshold) width
      rw [Nat.mul_comm j k, ← Nat.mul_assoc]
      change b + width * j = n
      dsimp only [b, j] at *
      omega
    have htotal : Cut.total (List.replicate j K) = (j * k) • W.step := by
      rw [Cut.total_replicate, hK, ← mul_nsmul, Nat.mul_comm k j]
    refine ⟨(b, τ), by simp [hb, hb'], List.replicate j K, ?_, ?_, ?_⟩
    · intro K' hmem
      simp [List.eq_of_mem_replicate hmem]
    · simpa only [htotal, hlen] using W.label_shift_mul b τ hb (j * k)
    · simpa only [htotal, hlen] using W.option_shift_mul b τ hb (j * k)

/-- A lower bound from initial comparisons and one window of proposed cut comparisons. -/
theorem lower [Finite TypeId] (W : Window M C) (actual : ∀ x, G x = (M.cut G x).value)
    (K : Cut) (k : ℕ) (hk : 0 < k) (hK : K.value = k • W.step)
    (checked : ∀ n τ, n < W.threshold → C (n, τ) ≤ G (n, τ))
    (reference : ∀ n τ, W.threshold ≤ n → n < W.threshold + W.period * k →
      C (n, τ) ≤ (M.cut C (n, τ)).value)
    (witnesses : ∀ n τ, W.threshold ≤ n → n < W.threshold + W.period * k →
      (M.cut C (n, τ)).LowerWitness K)
    (x : ℕ × TypeId) : C x ≤ G x := by
  let := Fintype.ofFinite TypeId
  refine Affine.lower M actual (W.cover K k W.threshold hk hK le_rfl) ?_ ?_ ?_ x
  · rintro ⟨n, τ⟩ hn
    exact checked n τ (by simpa [cover] using hn)
  · rintro ⟨n, τ⟩ hn
    obtain ⟨ha, hb⟩ : W.threshold ≤ n ∧ n < W.threshold + W.period * k := by
      simpa [cover] using hn
    exact reference n τ ha hb
  · rintro ⟨n, τ⟩ hn K' hmem
    obtain ⟨ha, hb⟩ : W.threshold ≤ n ∧ n < W.threshold + W.period * k := by
      simpa [cover] using hn
    have he : K' = K := by simpa [cover] using hmem
    exact he.symm ▸ witnesses n τ ha hb

/-- An upper bound from initial comparisons and one window of proposed cut comparisons. -/
theorem upper [Finite TypeId] (W : Window M C) (actual : ∀ x, G x = (M.cut G x).value)
    (K : Cut) (k : ℕ) (hk : 0 < k) (hK : K.value = k • W.step)
    (checked : ∀ n τ, n < W.threshold → G (n, τ) ≤ C (n, τ))
    (reference : ∀ n τ, W.threshold ≤ n → n < W.threshold + W.period * k →
      (M.cut C (n, τ)).value ≤ C (n, τ))
    (witnesses : ∀ n τ, W.threshold ≤ n → n < W.threshold + W.period * k →
      (M.cut C (n, τ)).UpperWitness K)
    (x : ℕ × TypeId) : G x ≤ C x := by
  let := Fintype.ofFinite TypeId
  refine Affine.upper M actual (W.cover K k W.threshold hk hK le_rfl) ?_ ?_ ?_ x
  · rintro ⟨n, τ⟩ hn
    exact checked n τ (by simpa [cover] using hn)
  · rintro ⟨n, τ⟩ hn
    obtain ⟨ha, hb⟩ : W.threshold ≤ n ∧ n < W.threshold + W.period * k := by
      simpa [cover] using hn
    exact reference n τ ha hb
  · rintro ⟨n, τ⟩ hn K' hmem
    obtain ⟨ha, hb⟩ : W.threshold ≤ n ∧ n < W.threshold + W.period * k := by
      simpa [cover] using hn
    have he : K' = K := by simpa [cover] using hmem
    exact he.symm ▸ witnesses n τ ha hb

/-- Initial value equalities and a window with witnesses for both players give exact values. -/
theorem exact_value [Finite TypeId] (W : Window M C) (actual : ∀ x, G x = (M.cut G x).value)
    (smaller : ∀ x y, M.smaller y x → y.1 < x.1)
    (K : Cut) (k : ℕ) (hk : 0 < k) (hK : K.value = k • W.step)
    (checked : ∀ n τ, n < W.threshold + W.period * k → C (n, τ) = G (n, τ))
    (witnesses : ∀ n τ, W.threshold ≤ n → n < W.threshold + W.period * k →
      (M.cut C (n, τ)).LowerWitness K ∧ (M.cut C (n, τ)).UpperWitness K)
    (x : ℕ × TypeId) : C x = G x := by
  let := Fintype.ofFinite TypeId
  refine Affine.exact_value M actual
    (W.cover K k (W.threshold + W.period * k) hk hK (Nat.le_add_right _ _)) ?_ ?_ ?_ x
  · rintro ⟨n, τ⟩ hn
    exact checked n τ (by simpa [cover] using hn)
  · rintro ⟨n, τ⟩ hn
    have hb : n < W.threshold + W.period * k := (by
      simpa [cover] using hn : W.threshold ≤ n ∧ n < W.threshold + W.period * k).2
    have hpre (y : ℕ × TypeId) (hy : M.smaller y (n, τ)) : C y = G y :=
      checked y.1 y.2 ((smaller _ y hy).trans hb)
    have hcuts : (M.cut C (n, τ)).value = (M.cut G (n, τ)).value := le_antisymm
      (M.cut_value_mono _ fun y hy ↦ (hpre y hy).le)
      (M.cut_value_mono _ fun y hy ↦ (hpre y hy).ge)
    exact (checked n τ hb).trans ((actual _).trans hcuts.symm)
  · rintro ⟨n, τ⟩ hn K' hmem
    obtain ⟨ha, hb⟩ : W.threshold ≤ n ∧ n < W.threshold + W.period * k := by
      simpa [cover] using hn
    have he : K' = K := by simpa [cover] using hmem
    exact he.symm ▸ witnesses n τ ha hb

/-- A zero increment has no moves and needs no witness comparisons. -/
theorem exact_of_zero [Finite TypeId] (W : Window M C) (zero_step : W.step = 0)
    (actual : ∀ x, G x = (M.cut G x).value) (smaller : ∀ x y, M.smaller y x → y.1 < x.1)
    (checked : ∀ n τ, n < W.threshold + W.period → C (n, τ) = G (n, τ))
    (x : ℕ × TypeId) : C x = G x := by
  have hz : (Cut.mk [] []).value = 1 • W.step := by
    rw [zero_step, one_nsmul]
    exact zero_eq_gameFromOptions.symm
  exact W.exact_value actual smaller ⟨[], []⟩ 1 (by decide) hz
    (by simpa using checked) (by intro; simp [Cut.LowerWitness, Cut.UpperWitness]) x

end Window
end Xxoxxo.Affine

end
