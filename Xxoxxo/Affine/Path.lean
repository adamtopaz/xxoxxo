/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Background
public import Xxoxxo.Board

/-! # Affine assignments and option covariance for periodic Clobber paths -/

@[expose] public section

namespace Xxoxxo.Affine

variable {background : Word}

/-- The reference word obtained by shortening the interior and keeping the endpoints. -/
def seedWord (T d : ℕ) (w : Word) : Word :=
  if w.length < T + d then w
  else w.take (T + (w.length - T) % d - 1) ++ [w.getLastD .x]

/-- Short words retain their actual value. Longer words add one increment for each period. -/
noncomputable def pathProposal (T d : ℕ) (D : Game.{0}) (w : Word) : Game.{0} :=
  if w.length < T + d then value w
  else value (seedWord T d w) + ((w.length - T) / d) • D

/-- The cut obtained by evaluating the fragments with the affine assignment. -/
noncomputable def pathCut (T d : ℕ) (D : Game.{0}) (w : Word) : Game.{0} :=
  gameFromOptions (optionValues (pathProposal T d D) w .x)
    (optionValues (pathProposal T d D) w .o)

/-- The affine assignment uses exactly the true value in the initial window. -/
theorem pathProposal_short {T d : ℕ} {D : Game.{0}} {w : Word} (h : w.length < T + d) :
    pathProposal T d D w = value w := by
  simp [pathProposal, h]

/-- The seed for a periodic path keeps its phase and endpoints. -/
theorem seedWord_pathFamily {T d n : ℕ} (hT : 2 ≤ T) (hn : T + d ≤ n)
    (ends : PathEnds background) :
    seedWord T d (pathFamily background n ends) =
      pathFamily background (T + (n - T) % d) ends := by
  unfold seedWord
  rw [pathFamily_length, ite_eq_right (by omega), pathFamily_getLastD _ (by omega)]
  have hle := Nat.mod_le (n - T) d
  exact pathFamily_take_end _ (by omega) (by omega)

/-- The assignment of a periodic path is the reference value plus its affine increment. -/
theorem pathProposal_pathFamily {T d n : ℕ} (hT : 2 ≤ T) (hn : T ≤ n)
    (ends : PathEnds background) (D : Game.{0}) :
    pathProposal T d D (pathFamily background n ends) =
      value (pathFamily background (T + (n - T) % d) ends) + ((n - T) / d) • D := by
  by_cases hs : n < T + d
  · have hlt : n - T < d := by omega
    rw [pathProposal_short (by simpa using hs), Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    simp [show T + (n - T) = n by omega]
  · unfold pathProposal
    rw [pathFamily_length, ite_eq_right hs, seedWord_pathFamily hT (by omega)]

/-- Increasing the length of a periodic path by d adds D to the proposed value. -/
theorem pathProposal_step {T d n : ℕ} (hT : 2 ≤ T) (hd : 0 < d) (hn : T ≤ n)
    (ends : PathEnds background) (D : Game.{0}) :
    pathProposal T d D (pathFamily background (n + d) ends) =
      pathProposal T d D (pathFamily background n ends) + D := by
  rw [pathProposal_pathFamily hT (by omega), pathProposal_pathFamily hT hn]
  rw [show n + d - T = (n - T) + d by omega]
  simp [Nat.add_div_right _ hd, add_nsmul, one_nsmul, add_assoc]

private noncomputable def pathFamilyOption (assign : Word → Game.{0}) (ends : PathEnds background)
    (p : Stone) (l r : ℕ) (dir : Direction) : Game.{0} :=
  assign (pathFamily background l (ends.leftFragment p l r dir)) +
    assign (pathFamily background r (ends.rightFragment p l r dir))

private theorem mem_optionValues_pathFamily {assign : Word → Game.{0}}
    {ends : PathEnds background} {p : Stone} {n : ℕ} {g : Game.{0}} :
    g ∈ optionValues assign (pathFamily background n ends) p ↔
      ∃ l r dir, l + 1 + r = n ∧ PathLegal ends p l r dir ∧
        g = pathFamilyOption assign ends p l r dir := by
  rw [optionValues, List.mem_map]
  constructor
  · rintro ⟨pair, hp, rfl⟩
    obtain ⟨l, r, d, hlen, hlegal, rfl⟩ := mem_pathFamily_fragments.mp hp
    exact ⟨l, r, d, hlen, hlegal, rfl⟩
  · rintro ⟨l, r, d, hlen, hlegal, rfl⟩
    exact ⟨_, mem_pathFamily_fragments.mpr ⟨l, r, d, hlen, hlegal, rfl⟩, rfl⟩

/-- Translating an assignment by u under a periodic extension of each large
enough fragment translates the entire option set by u. -/
theorem pathOptions_family_shift {T n d : ℕ} (hT : 2 ≤ T)
    (hperiod : background.length ∣ d) (hn : 2 * T + d ≤ n)
    (assign : Word → Game.{0}) (u : Game.{0})
    (hshift : ∀ m ends, T ≤ m →
      assign (pathFamily background (m + d) ends) = assign (pathFamily background m ends) + u)
    (ends : PathEnds background) (p : Stone) :
    ∀ g, g ∈ optionValues assign (pathFamily background (n + d) ends) p ↔
      ∃ h ∈ optionValues assign (pathFamily background n ends) p, g = h + u := by
  have growLeft {l r : ℕ} (hl : T ≤ l) (dir : Direction) :
      (PathLegal ends p (l + d) r dir ↔ PathLegal ends p l r dir) ∧
        pathFamilyOption assign ends p (l + d) r dir =
          pathFamilyOption assign ends p l r dir + u := by
    obtain ⟨hlegal, hl', hr'⟩ := pathFamily_grow_left ends p hperiod (hT.trans hl) dir
    refine ⟨hlegal, ?_⟩
    simp only [pathFamilyOption, hl', hr', hshift l _ hl]
    ac_rfl
  have growRight {l r : ℕ} (hr : T ≤ r) (dir : Direction) :
      (PathLegal ends p l (r + d) dir ↔ PathLegal ends p l r dir) ∧
        pathFamilyOption assign ends p l (r + d) dir =
          pathFamilyOption assign ends p l r dir + u := by
    obtain ⟨hlegal, hl', hr'⟩ := pathFamily_grow_right ends p (hT.trans hr) dir
    refine ⟨hlegal, ?_⟩
    simp only [pathFamilyOption, hl', hr', hshift r _ hr, add_assoc]
  intro g
  simp only [mem_optionValues_pathFamily]
  constructor
  · rintro ⟨l, r, dir, hlen, hlegal, rfl⟩
    by_cases hl : T + d ≤ l
    · obtain ⟨hlegal', hvalue⟩ := growLeft (r := r) (show T ≤ l - d by omega) dir
      rw [show l - d + d = l by omega] at hlegal' hvalue
      exact ⟨_, ⟨l - d, r, dir, by omega, hlegal'.mp hlegal, rfl⟩, hvalue⟩
    · obtain ⟨hlegal', hvalue⟩ := growRight (l := l) (show T ≤ r - d by omega) dir
      rw [show r - d + d = r by omega] at hlegal' hvalue
      exact ⟨_, ⟨l, r - d, dir, by omega, hlegal'.mp hlegal, rfl⟩, hvalue⟩
  · rintro ⟨h, ⟨l, r, dir, hlen, hlegal, rfl⟩, rfl⟩
    by_cases hl : T ≤ l
    · obtain ⟨hlegal', hvalue⟩ := growLeft (r := r) hl dir
      exact ⟨l + d, r, dir, by omega, hlegal'.mpr hlegal, hvalue.symm⟩
    · obtain ⟨hlegal', hvalue⟩ := growRight (l := l) (show T ≤ r by omega) dir
      exact ⟨l, r + d, dir, by omega, hlegal'.mpr hlegal, hvalue.symm⟩

/-- Agreement on the shorter family words implies agreement on every option. -/
theorem pathOptionValues_eq_value {n : ℕ} (ends : PathEnds background) (p : Stone)
    (assign : Word → Game.{0})
    (h : ∀ m < n, ∀ tau,
      assign (pathFamily background m tau) = value (pathFamily background m tau)) :
    optionValues assign (pathFamily background n ends) p =
      optionValues value (pathFamily background n ends) p := by
  unfold optionValues
  apply List.map_congr_left
  intro pair hp
  obtain ⟨hl, hr⟩ := fragment_lengths_lt hp
  obtain ⟨a, b, ha, hb⟩ := pathFamily_fragments hp
  have he₁ := h pair.1.length (by simpa using hl) a
  have he₂ := h pair.2.length (by simpa using hr) b
  rw [← ha] at he₁
  rw [← hb] at he₂
  rw [he₁, he₂]

private theorem pathCut_le_value_of_shorter {T d n : ℕ} (ends : PathEnds background)
    (D : Game.{0}) (h : ∀ m < n, ∀ tau,
      pathProposal T d D (pathFamily background m tau) ≤ value (pathFamily background m tau)) :
    pathCut T d D (pathFamily background n ends) ≤ value (pathFamily background n ends) := by
  let w := pathFamily background n ends
  have ho (p : Stone) (pair : Word × Word) (hp : pair ∈ fragments w p) :
      pathProposal T d D pair.1 + pathProposal T d D pair.2 ≤ value pair.1 + value pair.2 := by
    obtain ⟨hl, hr⟩ := fragment_lengths_lt hp
    obtain ⟨a, b, ha, hb⟩ := pathFamily_fragments hp
    have he₁ := h pair.1.length (by simpa [w] using hl) a
    have he₂ := h pair.2.length (by simpa [w] using hr) b
    rw [← ha] at he₁
    rw [← hb] at he₂
    exact add_le_add he₁ he₂
  change pathCut T d D w ≤ value w
  rw [pathCut, value_eq_gameFromOptions]
  apply gameFromOptions_le_of_domination
  · intro l hl
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hl
    exact ⟨_, List.mem_map_of_mem hp, ho .x pair hp⟩
  · intro r hr
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, List.mem_map_of_mem hp, ho .o pair hp⟩

/-- The proposed cut bounds in the initial window imply the same bounds on the true values. -/
theorem path_initial_of_cut {T d B : ℕ} {D : Game.{0}}
    (hcut : ∀ n (ends : PathEnds background), T + d ≤ n → n < B →
      pathProposal T d D (pathFamily background n ends) ≤
        pathCut T d D (pathFamily background n ends)) :
    ∀ n (ends : PathEnds background), T + d ≤ n → n < B →
      pathProposal T d D (pathFamily background n ends) ≤ value (pathFamily background n ends) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ends hn hB
    refine (hcut n ends hn hB).trans (pathCut_le_value_of_shorter ends D ?_)
    intro m hm tau
    by_cases hm' : T + d ≤ m
    · exact ih m hm tau hm' (hm.trans hB)
    · rw [pathProposal_short (by simpa using Nat.lt_of_not_ge hm')]

end Xxoxxo.Affine
