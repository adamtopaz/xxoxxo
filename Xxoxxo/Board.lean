/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board.Geometry
public import Xxoxxo.Game

/-! # The value of a linear Clobber board

A move leaves a permanent vacancy. Play on the surviving words is independent,
so the option at that move is the disjunctive sum of the two fragment values.
-/

public section

namespace Xxoxxo

/-- The list of option values computed from an assignment on the fragments. -/
@[expose] noncomputable def optionValues (assign : Word → Game.{0}) (w : Word) (p : Stone) :
    List Game.{0} :=
  (fragments w p).map fun pair => assign pair.1 + assign pair.2

/-- The normal-play value of a contiguous Clobber word. -/
noncomputable def value (w : Word) : Game.{0} :=
  gameFromOptions
    ((fragments w .x).attach.map fun pair => value pair.val.1 + value pair.val.2)
    ((fragments w .o).attach.map fun pair => value pair.val.1 + value pair.val.2)
termination_by w.length
decreasing_by
  all_goals first | exact (fragment_lengths_lt pair.property).1 |
    exact (fragment_lengths_lt pair.property).2

/-- The value equation uses the sum of the two fragment values at each capture. -/
theorem value_eq_gameFromOptions (w : Word) :
    value w = gameFromOptions (optionValues value w .x) (optionValues value w .o) := by
  conv_lhs => rw [value]
  simp only [optionValues, List.attach_map_val
    (f := fun pair : Word × Word => value pair.1 + value pair.2)]

/-- A word with at most one stone has no moves for either player. -/
theorem value_eq_zero_of_length_le_one {w : Word} (h : w.length ≤ 1) : value w = 0 := by
  rw [value_eq_gameFromOptions, zero_eq_gameFromOptions]
  simp [optionValues, fragments_eq_nil_of_length_le_one h]

private noncomputable def familyOption (assign : Word → Game.{0}) (ends : Ends) (p : Stone)
    (l r : ℕ) (d : Direction) : Game.{0} :=
  assign (family l (ends.leftFragment p l r d)) + assign (family r (ends.rightFragment p l r d))

private theorem mem_optionValues_family {assign : Word → Game.{0}} {ends : Ends} {p : Stone}
    {n : ℕ} {g : Game.{0}} :
    g ∈ optionValues assign (family n ends) p ↔
      ∃ l r d, l + 1 + r = n ∧ FamilyLegal ends p l r d ∧
        g = familyOption assign ends p l r d := by
  rw [optionValues, List.mem_map]
  constructor
  · rintro ⟨pair, hp, rfl⟩
    obtain ⟨l, r, d, hlen, hlegal, rfl⟩ := mem_family_fragments.mp hp
    exact ⟨l, r, d, hlen, hlegal, rfl⟩
  · rintro ⟨l, r, d, hlen, hlegal, rfl⟩
    exact ⟨_, mem_family_fragments.mpr ⟨l, r, d, hlen, hlegal, rfl⟩, rfl⟩

/-- Translating an assignment by u under a six-cell extension of each large
enough fragment translates the entire option set by u. -/
theorem optionValues_family_shift {T n : ℕ} (hT : 2 ≤ T) (hn : 2 * T + 6 ≤ n)
    (assign : Word → Game.{0}) (u : Game.{0})
    (hshift : ∀ m ends, T ≤ m → assign (family (m + 6) ends) = assign (family m ends) + u)
    (ends : Ends) (p : Stone) :
    ∀ g, g ∈ optionValues assign (family (n + 6) ends) p ↔
      ∃ h ∈ optionValues assign (family n ends) p, g = h + u := by
  have growLeft {l r : ℕ} (hl : T ≤ l) (d : Direction) :
      (FamilyLegal ends p (l + 6) r d ↔ FamilyLegal ends p l r d) ∧
        familyOption assign ends p (l + 6) r d = familyOption assign ends p l r d + u := by
    obtain ⟨hlegal, hl', hr'⟩ := family_grow_left ends p (hT.trans hl) d
    refine ⟨hlegal, ?_⟩
    simp only [familyOption, hl', hr', hshift l _ hl]
    ac_rfl
  have growRight {l r : ℕ} (hr : T ≤ r) (d : Direction) :
      (FamilyLegal ends p l (r + 6) d ↔ FamilyLegal ends p l r d) ∧
        familyOption assign ends p l (r + 6) d = familyOption assign ends p l r d + u := by
    obtain ⟨hlegal, hl', hr'⟩ := family_grow_right ends p (hT.trans hr) d
    refine ⟨hlegal, ?_⟩
    simp only [familyOption, hl', hr', hshift r _ hr, add_assoc]
  intro g
  simp only [mem_optionValues_family]
  constructor
  · rintro ⟨l, r, d, hlen, hlegal, rfl⟩
    by_cases hl : T + 6 ≤ l
    · obtain ⟨hlegal', hvalue⟩ := growLeft (r := r) (show T ≤ l - 6 by omega) d
      rw [show l - 6 + 6 = l by omega] at hlegal' hvalue
      exact ⟨_, ⟨l - 6, r, d, by omega, hlegal'.mp hlegal, rfl⟩, hvalue⟩
    · obtain ⟨hlegal', hvalue⟩ := growRight (l := l) (show T ≤ r - 6 by omega) d
      rw [show r - 6 + 6 = r by omega] at hlegal' hvalue
      exact ⟨_, ⟨l, r - 6, d, by omega, hlegal'.mp hlegal, rfl⟩, hvalue⟩
  · rintro ⟨h, ⟨l, r, d, hlen, hlegal, rfl⟩, rfl⟩
    by_cases hl : T ≤ l
    · obtain ⟨hlegal', hvalue⟩ := growLeft (r := r) hl d
      exact ⟨l + 6, r, d, by omega, hlegal'.mpr hlegal, hvalue.symm⟩
    · obtain ⟨hlegal', hvalue⟩ := growRight (l := l) (show T ≤ r by omega) d
      exact ⟨l, r + 6, d, by omega, hlegal'.mpr hlegal, hvalue.symm⟩

end Xxoxxo
