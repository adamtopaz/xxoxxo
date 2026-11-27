/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.CycleWords

/-!
# Clobber on a cycle

A move opens the cycle into a path. We read that path from the target, in the direction of
capture. This choice of orientation makes reflected moves on a periodic `xxo` cycle yield
literally the same word. In particular the calculation counts moves across the seam.
-/

@[expose] public section

namespace Xxoxxo.Affine

/-- The position reached after `k ≤ n` steps from `i`, before taking the residue modulo `n`. -/
def cycleOffset (d : Direction) (n i k : ℕ) : ℕ :=
  match d with
  | .left => i + n - k
  | .right => i + k

/-- Read a stone on a circle in the given direction. The empty circle has no sources. -/
def cycleStone (w : Word) (i : ℕ) (d : Direction) (k : ℕ) : Stone :=
  w[(cycleOffset d w.length i k) % w.length]?.getD .x

/-- A capture vacates `i`. The first cell in the resulting path is the recolored target. -/
def cutCycle (w : Word) (p : Stone) (i : ℕ) (d : Direction) : Word :=
  List.ofFn fun j : Fin (w.length - 1) =>
    if j.val = 0 then p else cycleStone w i d (j + 1)

/-- All path positions obtainable with one capture, enumerating both directions at every cell. -/
def cyclePaths (w : Word) (p : Stone) : List Word :=
  (List.range w.length).flatMap fun i => [Direction.left, .right].filterMap fun d =>
    if cycleStone w i d 0 = p ∧ cycleStone w i d 1 = p.other then some (cutCycle w p i d)
    else none

/-- Normal-play value on a cycle, using the already defined path value after its first move. -/
noncomputable def cycleValue (w : Word) : Game.{0} :=
  gameFromOptions ((cyclePaths w .x).map value) ((cyclePaths w .o).map value)

private theorem mem_cyclePaths {w v : Word} {p : Stone} :
    v ∈ cyclePaths w p ↔ ∃ i < w.length, ∃ d,
      cycleStone w i d 0 = p ∧ cycleStone w i d 1 = p.other ∧ v = cutCycle w p i d := by
  simp only [cyclePaths, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, d, _, h⟩
    split at h
    · rename_i hlegal
      exact ⟨i, hi, d, hlegal.1, hlegal.2, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨i, hi, d, h₁, h₂, rfl⟩
    exact ⟨i, hi, d, by cases d <;> simp, by simp [h₁, h₂]⟩

private theorem cycleStone_repeat {t : ℕ} (ht : 0 < t) (i : ℕ) (d : Direction) (k : ℕ) :
    cycleStone (repeatXXO t) i d k = pattern (cycleOffset d (3 * t) i k) := by
  simp only [cycleStone, repeatXXO_length, repeatXXO_getElem? (Nat.mod_lt _ (by omega : 0 < 3 * t)),
    Option.getD_some, pattern, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 t)]

private def phaseOfSource : Stone → Direction → ℕ
  | .x, .left => 0
  | .x, .right => 1
  | .o, _ => 2

private theorem pattern_eq_white (j : ℕ) : pattern j = .o ↔ j % 3 = 2 := by
  unfold pattern
  split <;> simp_all

private theorem pattern_eq_black (j : ℕ) : pattern j = .x ↔ j % 3 ≠ 2 := by
  unfold pattern
  split <;> simp_all

private theorem stone_eq_of_white {a b : Stone} (h : a = .o ↔ b = .o) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem legal_repeat {t i : ℕ} (ht : 0 < t) (p : Stone) (d : Direction) :
    (cycleStone (repeatXXO t) i d 0 = p ∧ cycleStone (repeatXXO t) i d 1 = p.other) ↔
      i % 3 = phaseOfSource p d := by
  cases p <;> cases d <;>
    simp only [cycleStone_repeat ht, cycleOffset, phaseOfSource, Stone.other,
      pattern_eq_white, pattern_eq_black] <;> omega

/-- Phase and endpoints of the surviving word, indexed by its moving player. -/
def cycleEnds : Stone → Ends
  | .x => ⟨0, .x, .x⟩
  | .o => ⟨1, .o, .x⟩

private theorem cutCycle_repeat {t i : ℕ} (ht : 0 < t) (p : Stone) (d : Direction)
    (hi : i % 3 = phaseOfSource p d) :
    cutCycle (repeatXXO t) p i d = family (3 * t - 1) (cycleEnds p) := by
  apply List.ext_getElem (by simp [cutCycle])
  intro j hj _
  have hj' : j < 3 * t - 1 := by simpa [cutCycle] using hj
  simp only [cutCycle, family, List.getElem_ofFn, cycleStone_repeat ht]
  apply stone_eq_of_white
  by_cases hj₀ : j = 0
  · cases p <;> simp [hj₀, cycleEnds, Ends.color]
  by_cases hjLast : 3 * t - 1 - 1 - j = 0 <;> cases p <;> cases d <;>
    simp only [cycleEnds, Ends.color, hj₀, hjLast, ite_false, ite_true, cycleOffset,
      pattern_eq_white, phaseOfSource, reduceCtorEq, iff_false, Fin.val_zero, Fin.val_one,
      Nat.zero_add] at hi ⊢ <;> omega

/-- For each player all legal moves give a single path, and that path occurs. -/
theorem mem_cyclePaths_repeat {t : ℕ} (ht : 0 < t) (p : Stone) (v : Word) :
    v ∈ cyclePaths (repeatXXO t) p ↔ v = family (3 * t - 1) (cycleEnds p) := by
  rw [mem_cyclePaths]
  constructor
  · rintro ⟨i, _, d, h₁, h₂, rfl⟩
    exact cutCycle_repeat ht p d ((legal_repeat ht p d).mp ⟨h₁, h₂⟩)
  · rintro rfl
    let i := phaseOfSource p .right
    have hi : i < 3 := by cases p <;> decide
    have hres : i % 3 = phaseOfSource p .right := Nat.mod_eq_of_lt hi
    obtain ⟨h₁, h₂⟩ := (legal_repeat ht p .right).mpr hres
    exact ⟨i, by rw [repeatXXO_length]; omega, .right, h₁, h₂,
      (cutCycle_repeat ht p .right hres).symm⟩

/-- On a nonempty `xxo` cycle, game equality identifies all moves by the same player. -/
theorem cycleValue_repeat_eq_cut {t : ℕ} (ht : 0 < t) :
    cycleValue (repeatXXO t) = cycleCutValue t := by
  apply gameFromOptions_eq_of_mem_iff <;>
    simp [List.mem_map, mem_cyclePaths_repeat ht, cycleEnds, cycleLeftPath, cycleRightPath, eq_comm]

/-- Reading a black move from its target gives a whole number of blocks between two black ends. -/
theorem cycleLeftPath_succ (t : ℕ) :
    cycleLeftPath (t + 1) = .x :: (repeatXXO t ++ [.x]) := by
  apply List.ext_getElem?'
  intro j hj
  have hj' : j < 3 * t + 2 := by
    simp [cycleLeftPath] at hj
    omega
  rw [cycleLeftPath, family_getElem? _ (by omega)]
  cases j with
  | zero => rfl
  | succ j =>
    rw [List.getElem?_cons_succ]
    by_cases h : j < 3 * t
    · rw [List.getElem?_append_left (by simpa using h), repeatXXO_getElem? h]
      simp [Ends.color, show 3 * (t + 1) - 1 - 1 - (j+1) ≠ 0 by omega]
    · have he : j = 3 * t := by omega
      subst j
      rw [List.getElem?_append_right (by simp)]
      simp [Ends.color, show 3 * (t + 1) - 1 - 1 - (3 * t + 1) = 0 by omega]

/-- With at least two blocks, a white move opens the cycle to an `oxo` prefix and an `xx` suffix. -/
theorem cycleRightPath_add_two (t : ℕ) :
    cycleRightPath (t + 2) = [.o, .x, .o] ++ repeatXXO t ++ [.x, .x] := by
  apply List.ext_getElem?'
  intro j hj
  have hj' : j < 3 * t + 5 := by
    simp [cycleRightPath] at hj
    omega
  rw [cycleRightPath, family_getElem? _ (by omega), List.append_assoc]
  by_cases h : j < 3
  · have hj₀ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj₀ with rfl | rfl | rfl <;>
      simp [Ends.color, pattern, show 3 * (t + 2) - 1 - 1 - 1 ≠ 0 by omega,
        show 3 * (t + 2) - 1 - 1 - 2 ≠ 0 by omega]
  rw [List.getElem?_append_right (by simpa using (by omega : 3 ≤ j))]
  change _ = (repeatXXO t ++ [.x, .x])[j - 3]?
  by_cases hmid : j - 3 < 3 * t
  · rw [List.getElem?_append_left (by simpa using hmid), repeatXXO_getElem? hmid]
    simp [Ends.color, show j ≠ 0 by omega, show 3 * (t+2)-1-1-j ≠ 0 by omega,
      pattern, show (1 + (j-1)) % 3 = (j-3) % 3 by omega]
  · rw [List.getElem?_append_right (by rw [repeatXXO_length]; omega), repeatXXO_length]
    have hlast : j = 3 * t + 3 ∨ j = 3 * t + 4 := by omega
    rcases hlast with rfl | rfl <;>
      simp [Ends.color, pattern] <;> omega

/-- The white option on the three-cell cycle is the two-cell switch `ox`, worth star. -/
theorem cycleRightPath_one_value : value (cycleRightPath 1) = star := by
  change value [.o, .x] = star
  rw [value_eq_gameFromOptions, star_eq_gameFromOptions]
  have hx : fragments [.o, .x] .x = [([.x], [])] := by decide
  have ho : fragments [.o, .x] .o = [([], [.o])] := by decide
  simp [optionValues, hx, ho, value_eq_zero_of_length_le_one (w := [.x]) (by decide),
    value_eq_zero_of_length_le_one (w := [.o]) (by decide),
    value_eq_zero_of_length_le_one (w := []) (by decide)]

end Xxoxxo.Affine

end
