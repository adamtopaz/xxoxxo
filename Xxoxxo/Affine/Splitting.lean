/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Window
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local splitting and the option-translation threshold

A splitting move has a fixed summand and a bounded number of typed fragments.
Unused slots can hold a fragment of length zero. If any long fragment can be
extended or shortened in place, a length bound gives the two inclusions of
the translated option sets.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Affine

open scoped BigOperators

universe u

/-- Typed fragment slots of a local move, padded to arity `r`. -/
structure SplitMove (TypeId : Type u) (r : ℕ) where
  fragments : Fin r → ℕ × TypeId
  fixed : Game.{0}

namespace SplitMove

variable {TypeId : Type u} {r : ℕ}

/-- Total number of cells in the fragments. -/
def length (m : SplitMove TypeId r) : ℕ := ∑ i, (m.fragments i).1

/-- The same move as a list of fragments. -/
def toMove (m : SplitMove TypeId r) : Move (ℕ × TypeId) := ⟨List.ofFn m.fragments, m.fixed⟩

/-- Evaluate an assignment in each fragment, then add the fixed game. -/
def eval (C : (ℕ × TypeId) → Game.{0}) (m : SplitMove TypeId r) : Game.{0} :=
  (∑ i, C (m.fragments i)) + m.fixed

theorem toMove_eval (C : (ℕ × TypeId) → Game.{0}) (m : SplitMove TypeId r) :
    m.toMove.eval C = m.eval C := by
  simp [toMove, Move.eval, eval, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- Grow only the length in slot `i`, leaving the other fragments and fixed game unchanged. -/
def grow (m : SplitMove TypeId r) (i : Fin r) (d : ℕ) : SplitMove TypeId r :=
  ⟨Function.update m.fragments i ((m.fragments i).1 + d, (m.fragments i).2), m.fixed⟩

@[simp] theorem grow_self (m : SplitMove TypeId r) (i : Fin r) (d : ℕ) :
    (m.grow i d).fragments i = ((m.fragments i).1 + d, (m.fragments i).2) := by
  simp [grow]

@[simp] theorem grow_other (m : SplitMove TypeId r) {i j : Fin r} (h : j ≠ i) (d : ℕ) :
    (m.grow i d).fragments j = m.fragments j := by
  simp [grow, Function.update_of_ne h]

theorem eval_grow (C : (ℕ × TypeId) → Game.{0}) {T d : ℕ} (D : Game.{0})
    (shift : ∀ n τ, T ≤ n → C (n + d, τ) = C (n, τ) + D)
    (m : SplitMove TypeId r) (i : Fin r) (hi : T ≤ (m.fragments i).1) :
    (m.grow i d).eval C = m.eval C + D := by
  have hrest : ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, C ((m.grow i d).fragments j) =
      ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, C (m.fragments j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [grow_other m (Finset.ne_of_mem_erase hj)]
  have hsplit (f : Fin r → Game.{0}) := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) f
    (Finset.mem_univ i)
  rw [eval, eval, ← hsplit (fun j ↦ C ((m.grow i d).fragments j)),
    ← hsplit (fun j ↦ C (m.fragments j)), hrest, grow_self, shift _ _ hi]
  change _ + m.fixed = _
  ac_rfl

end SplitMove

/-- The length at which both directions of local resizing can choose a long fragment. -/
def splittingThreshold (r T d c : ℕ) : ℕ := r * T + (r - 1) * d + c + 1 - r

private theorem exists_long_slot {r : ℕ} (len : Fin r → ℕ) (T : ℕ)
    (h : r * (T - 1) < ∑ i, len i) : ∃ i, T ≤ len i := by
  by_contra! hnone
  have hsum : ∑ i, len i ≤ r * (T - 1) := calc
    _ ≤ ∑ _ : Fin r, (T - 1) := Finset.sum_le_sum fun i _ ↦ by have := hnone i; omega
    _ = _ := by simp
  omega

private theorem threshold_add_period {r T d c : ℕ} (hr : 0 < r) (hd : 0 < d) :
    splittingThreshold r T d c + d = r * (T + d - 1) + c + 1 := by
  have hr' : (r - 1) + 1 = r := by omega
  have hmul : (r - 1) * d + d = r * d := by
    rw [← Nat.add_one_mul, hr']
  have hsum : r * (T + d - 1) + r = r * T + r * d := by
    rw [← Nat.mul_succ, show (T + d - 1).succ = T + d by omega, Nat.mul_add]
  have hle : r ≤ (r - 1) * d + 1 := by
    simpa [hr'] using Nat.add_le_add_right (Nat.mul_le_mul_left (r - 1) hd) 1
  unfold splittingThreshold
  omega

/-- The evaluated option sets translate by `D` when a move can grow or shrink one long slot.

`moves` fixes the parent type and moving player. The deleted length and the exact identity
of the other fragment slots are part of the resize hypotheses.
-/
theorem split_coordinate_options_shift {TypeId : Type u} {r T d c : ℕ} (hd : 0 < d)
    (moves : ℕ → List (SplitMove TypeId r)) (C : (ℕ × TypeId) → Game.{0}) (D : Game.{0})
    (shift : ∀ n τ, T ≤ n → C (n + d, τ) = C (n, τ) + D)
    (lost : ∀ n m, m ∈ moves n → ∃ q, q ≤ c ∧ m.length + q = n)
    (grow : ∀ n m, m ∈ moves n → ∀ i, T ≤ (m.fragments i).1 → m.grow i d ∈ moves (n + d))
    (shrink : ∀ n m, m ∈ moves (n + d) → ∀ i, T + d ≤ (m.fragments i).1 →
      ∃ m' ∈ moves n, m'.grow i d = m)
    {n : ℕ} (hn : splittingThreshold r T d c ≤ n) (g : Game.{0}) :
    g ∈ (moves (n + d)).map (SplitMove.eval C) ↔
      ∃ h ∈ (moves n).map (SplitMove.eval C), g = h + D := by
  by_cases hr : r = 0
  · subst r
    have hn' : c < n := by
      have : c + 1 ≤ n := by simpa [splittingThreshold] using hn
      omega
    have no_moves (a : ℕ) (ha : c < a) (m : SplitMove TypeId 0) (hm : m ∈ moves a) : False := by
      obtain ⟨q, hqc, hq⟩ := lost a m hm
      have hz : m.length = 0 := by simp [SplitMove.length]
      omega
    constructor
    · intro hg
      obtain ⟨m, hm, _⟩ := List.mem_map.mp hg
      exact (no_moves _ (by omega) m hm).elim
    · rintro ⟨h, hh, _⟩
      obtain ⟨m, hm, _⟩ := List.mem_map.mp hh
      exact (no_moves _ hn' m hm).elim
  have hr' : 0 < r := by omega
  constructor
  · intro hg
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    obtain ⟨q, hqc, hq⟩ := lost (n + d) m hm
    have hb := threshold_add_period (T := T) (c := c) hr' hd
    have hlen : r * (T + d - 1) < m.length := by omega
    obtain ⟨i, hi⟩ := exists_long_slot (fun i ↦ (m.fragments i).1) (T + d) hlen
    obtain ⟨m', hm', rfl⟩ := shrink n m hm i hi
    have hi' : T ≤ (m'.fragments i).1 := by simp only [SplitMove.grow_self] at hi; omega
    exact ⟨m'.eval C, List.mem_map_of_mem hm', SplitMove.eval_grow C D shift m' i hi'⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hh
    obtain ⟨i, hi⟩ : ∃ i, T ≤ (m.fragments i).1 := by
      by_cases hT : T = 0
      · exact ⟨⟨0, hr'⟩, by omega⟩
      obtain ⟨q, hqc, hq⟩ := lost n m hm
      have he : r * (T - 1) + r = r * T := by
        rw [← Nat.mul_succ, show (T - 1).succ = T by omega]
      unfold splittingThreshold at hn
      exact exists_long_slot _ T (show r * (T - 1) < m.length by omega)
    exact List.mem_map.mpr ⟨m.grow i d, grow n m hm i hi, SplitMove.eval_grow C D shift m i hi⟩

/-- The local splitting rule in a game that deletes at least one cell per move. -/
theorem split_options_shift {TypeId : Type u} {r T d c : ℕ} (hd : 0 < d) (_hc : 0 < c)
    (moves : ℕ → List (SplitMove TypeId r)) (C : (ℕ × TypeId) → Game.{0}) (D : Game.{0})
    (shift : ∀ n τ, T ≤ n → C (n + d, τ) = C (n, τ) + D)
    (deleted : ∀ n m, m ∈ moves n → ∃ q, 0 < q ∧ q ≤ c ∧ m.length + q = n)
    (grow : ∀ n m, m ∈ moves n → ∀ i, T ≤ (m.fragments i).1 → m.grow i d ∈ moves (n + d))
    (shrink : ∀ n m, m ∈ moves (n + d) → ∀ i, T + d ≤ (m.fragments i).1 →
      ∃ m' ∈ moves n, m'.grow i d = m)
    {n : ℕ} (hn : splittingThreshold r T d c ≤ n) (g : Game.{0}) :
    g ∈ (moves (n + d)).map (SplitMove.eval C) ↔
      ∃ h ∈ (moves n).map (SplitMove.eval C), g = h + D :=
  split_coordinate_options_shift hd moves C D shift
    (fun m s hs ↦ by obtain ⟨q, _, hq, hlen⟩ := deleted m s hs; exact ⟨q, hq, hlen⟩)
    grow shrink hn g

end Xxoxxo.Affine

end
