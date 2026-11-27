/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board.Symmetry
public import Xxoxxo.Robust.Ups

/-! # Paths with one white stone

A black capture leaves only black stones. A white capture moves the unique
white stone to the end of one arm and isolates the other arm.
-/

public noncomputable section

namespace Xxoxxo

open Affine Robust

/-- A path with one white stone between two black arms. -/
def oneWhite (a b : ℕ) : Word := List.replicate a .x ++ .o :: List.replicate b .x

private theorem black_only_zero (w : Word) (hw : Stone.o ∉ w) : value w = 0 := by
  rw [value_eq_gameFromOptions, zero_eq_gameFromOptions]
  apply gameFromOptions_eq_of_mem_iff
  all_goals
    intro l
    simp only [List.not_mem_nil, iff_false, optionValues, List.mem_map]
    rintro ⟨pair, hp, _⟩
    obtain ⟨a, b, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := mem_fragments_iff_adjacent.mp hp <;>
      simp [Stone.other] at hw

private theorem white_split {a b : ℕ} {u v : Word} (h : oneWhite a b = u ++ .o :: v) :
    u = List.replicate a .x ∧ v = List.replicate b .x := by
  induction a generalizing u with
  | zero =>
    cases u with
    | nil => simpa [oneWhite] using h.symm
    | cons s u =>
      have he : List.replicate b Stone.x = u ++ .o :: v :=
        (List.cons.inj (by simpa [oneWhite] using h)).2
      have hm : Stone.o ∈ List.replicate b Stone.x := by rw [he]; simp
      simp at hm
  | succ a ih =>
    cases u with
    | nil => simp [oneWhite, List.replicate_succ] at h
    | cons s u =>
      obtain ⟨rfl, h'⟩ := List.cons.inj (show Stone.x :: oneWhite a b = s :: (u ++ .o :: v)
        by simpa [oneWhite, List.replicate_succ] using h)
      obtain ⟨rfl, rfl⟩ := ih h'
      simp [List.replicate_succ]

private theorem white_at_end {a : ℕ} {u : Word} (h : u ++ [Stone.x] = List.replicate a .x) :
    0 < a ∧ u = List.replicate (a - 1) .x := by
  cases a with
  | zero => simp at h
  | succ a =>
    rw [List.replicate_succ' (n := a)] at h
    exact ⟨Nat.succ_pos _, List.append_cancel_right h⟩

private theorem white_at_start {a : ℕ} {u : Word} (h : Stone.x :: u = List.replicate a .x) :
    0 < a ∧ u = List.replicate (a - 1) .x := by
  cases a with
  | zero => simp at h
  | succ a => rw [List.replicate_succ] at h; exact ⟨Nat.succ_pos _, (List.cons.inj h).2⟩

private theorem value_white_right (n : ℕ) :
    value (Stone.o :: List.replicate n .x) = value (oneWhite n 0) := by
  rw [← value_reverse]
  simp [oneWhite]

private theorem black_options_oneWhite {a b : ℕ} (h : 0 < a + b) (g : Game.{0}) :
    g ∈ optionValues value (oneWhite a b) .x ↔ g = 0 := by
  constructor
  · rintro hg
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨u, v, ⟨hword, rfl⟩ | ⟨hword, rfl⟩⟩ := mem_fragments_iff_adjacent.mp hp
    · obtain ⟨hu, rfl⟩ := white_split (u := u ++ [.x]) (by simpa [Stone.other] using hword)
      obtain ⟨_, rfl⟩ := white_at_end hu
      simp [black_only_zero _ (by simp : Stone.o ∉ List.replicate (a - 1) .x),
        black_only_zero _ (by simp : Stone.o ∉ Stone.x :: List.replicate b .x)]
    · obtain ⟨rfl, hv⟩ := white_split hword
      obtain ⟨_, rfl⟩ := white_at_start hv
      simp [black_only_zero _ (by simp : Stone.o ∉ List.replicate a .x ++ [.x]),
        black_only_zero _ (by simp : Stone.o ∉ List.replicate (b - 1) .x)]
  · rintro rfl
    cases a with
    | succ a =>
      have hw : oneWhite (a + 1) b =
          List.replicate a .x ++ Stone.x :: .o :: List.replicate b .x := by
        rw [oneWhite, List.replicate_succ' (n := a)]; simp
      rw [hw]
      exact List.mem_map.mpr ⟨_, adjacent_right_mem_fragments _ _ .x, by
        simp [black_only_zero _ (by simp : Stone.o ∉ List.replicate a .x),
          black_only_zero _ (by simp : Stone.o ∉ Stone.x :: List.replicate b .x)]⟩
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        have hw : oneWhite 0 (b + 1) = [] ++ Stone.o :: .x :: List.replicate b .x := by
          simp [oneWhite, List.replicate_succ]
        rw [hw]
        exact List.mem_map.mpr ⟨_, adjacent_left_mem_fragments [] _ .x, by
          simp [black_only_zero _ (by simp : Stone.o ∉ [Stone.x]),
            black_only_zero _ (by simp : Stone.o ∉ List.replicate b .x)]⟩

private theorem white_options_oneWhite (a b : ℕ) (g : Game.{0}) :
    g ∈ optionValues value (oneWhite a b) .o ↔
      (0 < a ∧ g = value (oneWhite (a - 1) 0)) ∨ (0 < b ∧ g = value (oneWhite (b - 1) 0)) := by
  constructor
  · intro hg
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨u, v, ⟨hword, rfl⟩ | ⟨hword, rfl⟩⟩ := mem_fragments_iff_adjacent.mp hp
    · obtain ⟨rfl, hv⟩ := white_split hword
      obtain ⟨hb, rfl⟩ := white_at_start hv
      exact Or.inr ⟨hb, by simp [black_only_zero _ (by simp : Stone.o ∉ List.replicate a .x),
        value_white_right]⟩
    · obtain ⟨hu, rfl⟩ := white_split (u := u ++ [.x]) (by simpa [Stone.other] using hword)
      obtain ⟨ha, rfl⟩ := white_at_end hu
      exact Or.inl ⟨ha, by simp [oneWhite,
        black_only_zero _ (by simp : Stone.o ∉ List.replicate b .x)]⟩
  · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      have hw : oneWhite (a + 1) b =
          List.replicate a .x ++ Stone.x :: .o :: List.replicate b .x := by
        rw [oneWhite, List.replicate_succ' (n := a)]; simp
      rw [hw]
      exact List.mem_map.mpr ⟨_, adjacent_left_mem_fragments _ _ .o, by
        simp [oneWhite, black_only_zero _ (by simp : Stone.o ∉ List.replicate b .x)]⟩
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      have hw : oneWhite a (b + 1) =
          List.replicate a .x ++ Stone.o :: .x :: List.replicate b .x := by
        simp [oneWhite, List.replicate_succ]
      rw [hw]
      exact List.mem_map.mpr ⟨_, adjacent_right_mem_fragments _ _ .o, by
        simp [black_only_zero _ (by simp : Stone.o ∉ List.replicate a .x), value_white_right]⟩

/-- The recurrence for a white stone at the end of a nonempty black run. -/
theorem oneWhite_end_succ (a : ℕ) :
    value (oneWhite (a + 1) 0) = (upCutTo (value (oneWhite a 0))).value := by
  rw [value_eq_gameFromOptions (oneWhite (a + 1) 0)]
  apply gameFromOptions_eq_of_mem_iff
  · intro g; simp [black_options_oneWhite (by omega : 0 < (a + 1) + 0), upCutTo]
  · intro g; simp [white_options_oneWhite, upCutTo]

/-- Both parities of the end - stone formula, including the smallest two nonterminal words. -/
theorem oneWhite_end (k : ℕ) :
    value (oneWhite (2 * k + 1) 0) = (2 * k) • up + star ∧
    value (oneWhite (2 * k + 2) 0) = (2 * k + 1) • up := by
  induction k with
  | zero =>
    have h : value (oneWhite 0 0) = 0 := value_eq_zero_of_length_le_one (by simp [oneWhite])
    have hs : value (oneWhite 1 0) = star := by
      rw [oneWhite_end_succ 0, h]; exact star_eq_gameFromOptions.symm
    change value (oneWhite 1 0) = 0 • up + star ∧ value (oneWhite 2 0) = 1 • up
    simp only [zero_nsmul, zero_add, one_nsmul]
    exact ⟨hs, by rw [oneWhite_end_succ 1, hs]; exact up_eq_gameFromOptions.symm⟩
  | succ k ih =>
    have ho : value (oneWhite (2 * (k + 1) + 1) 0) = (2 * (k + 1)) • up + star := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, oneWhite_end_succ, ih.2]
      exact (nsmul_up_add_star_presentation (2 * k)).symm
    refine ⟨ho, ?_⟩
    rw [oneWhite_end_succ (2 * (k + 1) + 1), ho]
    exact (nsmul_up_presentation _).symm

/-- The single white stone may enter either nonempty arm. -/
theorem oneWhite_value (a b : ℕ) :
    value (oneWhite (a + 1) (b + 1)) =
      gameFromOptions [0] [value (oneWhite a 0), value (oneWhite b 0)] := by
  rw [value_eq_gameFromOptions (oneWhite (a + 1) (b + 1))]
  apply gameFromOptions_eq_of_mem_iff
  · intro g; simp [black_options_oneWhite (by omega : 0 < (a + 1) + (b + 1))]
  · intro g; simp [white_options_oneWhite]

end Xxoxxo
end
