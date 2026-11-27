/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-!
# Bounds for finite outcome rows

A deterministic orbit in a finite state space is eventually periodic. A row
whose bits change in only one direction is fixed by its width. Both bounds
are given explicitly in terms of the finite state spaces.
-/

public section

namespace Xxoxxo.Robust

universe u v

/-- The state after `n` applications of a deterministic update. -/
@[expose] def orbit {α : Type u} (update : α → α) (initial : α) : ℕ → α
  | 0 => initial
  | n + 1 => update (orbit update initial n)

@[simp] theorem orbit_zero {α : Type u} (update : α → α) (initial : α) :
    orbit update initial 0 = initial := rfl

@[simp] theorem orbit_succ {α : Type u} (update : α → α) (initial : α) (n : ℕ) :
    orbit update initial (n + 1) = update (orbit update initial n) := rfl

theorem orbit_add {α : Type u} (update : α → α) (initial : α) (m n : ℕ) :
    orbit update initial (m + n) = orbit update (orbit update initial m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, orbit_succ, orbit_succ, ih]

theorem orbit_eq_after {α : Type u} {update : α → α} {initial : α} {m n : ℕ}
    (he : orbit update initial m = orbit update initial n) (j : ℕ) :
    orbit update initial (m + j) = orbit update initial (n + j) := by
  rw [orbit_add, orbit_add, he]

/-- A deterministic finite-state sequence repeats by the cardinality of the state space. -/
theorem orbit_eventually_periodic {α : Type u} [Fintype α] (update : α → α) (initial : α) :
    ∃ start period, 0 < period ∧ start + period ≤ Fintype.card α ∧
      ∀ n, start ≤ n → orbit update initial (n + period) = orbit update initial n := by
  have card_lt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) ↦ orbit update initial i.val) card_lt
  have ordered : ∃ a b : Fin (Fintype.card α + 1),
      a.val < b.val ∧ orbit update initial a.val = orbit update initial b.val := by
    by_cases hlt : i.val < j.val
    · exact ⟨i, j, hlt, he⟩
    · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      exact ⟨j, i, by omega, he.symm⟩
  obtain ⟨i, j, hlt, he⟩ := ordered
  refine ⟨i.val, j.val - i.val, by omega, by have := j.isLt; omega, ?_⟩
  intro n hn
  have hn' := orbit_eq_after he (n - i.val)
  rwa [show i.val + (n - i.val) = n by omega,
    show j.val + (n - i.val) = n + (j.val - i.val) by omega, eq_comm] at hn'

private def markedBits {α : Type u} [Fintype α] (chosen : Bool) (row : α → Bool) : Finset α :=
  Finset.univ.filter fun i ↦ row i = chosen

private theorem proper_bits {α : Type u} [Fintype α] (chosen : Bool) {r s : α → Bool}
    (hs : ∀ i, r i = chosen → s i = chosen) (hne : r ≠ s) :
    markedBits chosen r ⊂ markedBits chosen s := by
  classical
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs i (Finset.mem_filter.mp hi).2⟩
  · intro he
    apply hne
    funext i
    have hh : r i = chosen ↔ s i = chosen := by
      have mem := Finset.ext_iff.mp he i
      simpa [markedBits] using mem
    cases chosen <;> cases hr : r i <;> cases hs' : s i <;> simp_all

/-- If the selected bit can only spread, the row is fixed from the row width onward.

Choose `true` for componentwise increasing rows and `false` for decreasing rows. -/
theorem orbit_row_stabilizes {α : Type u} [Fintype α] (update : (α → Bool) → (α → Bool))
    (initial : α → Bool) (chosen : Bool)
    (monotone : ∀ n i, orbit update initial n i = chosen →
      orbit update initial (n + 1) i = chosen) :
    ∀ n, Fintype.card α ≤ n → orbit update initial n = orbit update initial (Fintype.card α) := by
  classical
  have duplicate : ∃ j ≤ Fintype.card α, orbit update initial j = orbit update initial (j + 1) := by
    by_contra! h
    have growth (j : ℕ) (hj : j ≤ Fintype.card α + 1) :
        j ≤ (markedBits chosen (orbit update initial j)).card := by
      induction j with
      | zero => omega
      | succ j ih =>
        have hlt := Finset.card_lt_card (proper_bits chosen (monotone j) (h j (by omega)))
        have hj' := ih (by omega)
        omega
    have too_many := growth (Fintype.card α + 1) le_rfl
    have within := Finset.card_le_univ
      (markedBits chosen (orbit update initial (Fintype.card α + 1)))
    omega
  obtain ⟨j, hj, he⟩ := duplicate
  have fixed (m : ℕ) (hm : j ≤ m) : orbit update initial m = orbit update initial j := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    rw [orbit_add]
    induction l with
    | zero => rfl
    | succ l ih => rw [orbit_succ, ih]; exact he.symm
  intro n hn
  exact (fixed n (hj.trans hn)).trans (fixed _ hj).symm

end Xxoxxo.Robust

end
