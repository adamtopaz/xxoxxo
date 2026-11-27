/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import CombinatorialGames.Game.Basic
public import CombinatorialGames.Game.Special
import CombinatorialGames.Tactic.GameCmp

/-!
# Finite presentations of games

An option list presents the set of its entries. The comparison formula and the sum formula
allow us to work with these presentations directly in the quotient by game equivalence.
-/

@[expose] public section

namespace Xxoxxo

open Set

universe u v

/-- The set of entries of an option list. -/
def optionSet {α : Type u} (l : List α) : Set α := Set.range l.get

instance {α : Type u} (l : List α) : Small.{v} (optionSet l) := small_range l.get

@[simp] theorem mem_optionSet {α : Type u} {a : α} {l : List α} :
    a ∈ optionSet l ↔ a ∈ l := List.mem_iff_get.symm

@[simp] theorem optionSet_nil {α : Type u} : optionSet ([] : List α) = ∅ := by
  ext x
  simp

@[simp] theorem optionSet_singleton {α : Type u} (a : α) : optionSet [a] = {a} := by
  ext x
  simp

@[simp] theorem optionSet_append {α : Type u} (l r : List α) :
    optionSet (l ++ r) = optionSet l ∪ optionSet r := by
  ext x
  simp

@[simp] theorem optionSet_map {α : Type u} {β : Type*} (f : α → β) (l : List α) :
    optionSet (l.map f) = f '' optionSet l := by
  ext x
  simp

/-- The game presented by a list of Left options and a list of Right options. -/
noncomputable def gameFromOptions (L R : List Game.{u}) : Game.{u} :=
  !{optionSet L | optionSet R}

theorem gameFromOptions_map_mk (L R : List IGame.{u}) :
    gameFromOptions (L.map Game.mk) (R.map Game.mk) = Game.mk !{optionSet L | optionSet R} := by
  simp [gameFromOptions]

/-- Conway's recursive comparison criterion for finite presentations. -/
theorem gameFromOptions_le_iff {L R L' R' : List Game.{u}} :
    gameFromOptions L R ≤ gameFromOptions L' R' ↔
      (∀ l ∈ L, ¬ gameFromOptions L' R' ≤ l) ∧
      (∀ r ∈ R', ¬ r ≤ gameFromOptions L R) := by
  simpa only [gameFromOptions, mem_optionSet] using
    (Game.ofSets_le_ofSets_iff (s₁ := optionSet L) (t₁ := optionSet R)
      (s₂ := optionSet L') (t₂ := optionSet R'))

/-- A larger Left option or a smaller Right option can dominate another option. -/
theorem gameFromOptions_le_of_domination {L R L' R' : List Game.{u}}
    (hL : ∀ l ∈ L, ∃ l' ∈ L', l ≤ l') (hR : ∀ r' ∈ R', ∃ r ∈ R, r ≤ r') :
    gameFromOptions L R ≤ gameFromOptions L' R' := by
  have hSelf := gameFromOptions_le_iff.mp (le_refl (gameFromOptions L R))
  have hSelf' := gameFromOptions_le_iff.mp (le_refl (gameFromOptions L' R'))
  refine gameFromOptions_le_iff.mpr ⟨?_, ?_⟩
  · intro l hl h
    obtain ⟨l', hl', hle⟩ := hL l hl
    exact hSelf'.1 l' hl' (h.trans hle)
  · intro r' hr' h
    obtain ⟨r, hr, hle⟩ := hR r' hr'
    exact hSelf.2 r hr (hle.trans h)

theorem gameFromOptions_eq_of_mem_iff {L R L' R' : List Game.{u}}
    (hL : ∀ l, l ∈ L ↔ l ∈ L') (hR : ∀ r, r ∈ R ↔ r ∈ R') :
    gameFromOptions L R = gameFromOptions L' R' := by
  have hsL : optionSet L = optionSet L' := Set.ext fun l ↦ by simpa using hL l
  have hsR : optionSet R = optionSet R' := Set.ext fun r ↦ by simpa using hR r
  simp only [gameFromOptions, hsL, hsR]

/-- The disjunctive sum can move in either of its components. -/
theorem gameFromOptions_add (L R L' R' : List Game.{u}) :
    gameFromOptions L R + gameFromOptions L' R' =
      gameFromOptions
        (L.map (· + gameFromOptions L' R') ++ L'.map (gameFromOptions L R + ·))
        (R.map (· + gameFromOptions L' R') ++ R'.map (gameFromOptions L R + ·)) := by
  unfold gameFromOptions
  conv_lhs =>
    rw [Game.ofSets_eq_mk, Game.ofSets_eq_mk, ← Game.mk_add,
      IGame.ofSets_add_ofSets, Game.mk_ofSets]
  simp only [Set.image_union, Set.image_image, Game.mk_add, Game.out_eq,
    ← Game.ofSets_eq_mk, optionSet_append, optionSet_map]

/-- The game star, `{0 | 0}`. -/
noncomputable def star : Game.{0} := Game.mk IGame.star

/-- The game up, `{0 | star}`. -/
noncomputable def up : Game.{0} := Game.mk IGame.up

theorem zero_eq_gameFromOptions : (0 : Game.{0}) = gameFromOptions [] [] := by
  rw [Game.zero_def, ofSets_eq_ofSets_cases]
  simp only [gameFromOptions, optionSet_nil]

theorem star_eq_gameFromOptions : star = gameFromOptions [0] [0] := by
  rw [star, IGame.star, Game.mk_ofSets', ofSets_eq_ofSets_cases]
  simp [gameFromOptions]

theorem up_eq_gameFromOptions : up = gameFromOptions [0] [star] := by
  simp [up, IGame.up, gameFromOptions, star]

/-- In `up + up`, the Left option `up` can be bypassed through `star`. -/
theorem two_up_presentation : 2 • up = gameFromOptions [0] [up + star] := by
  have h : IGame.up.{0} + IGame.up ≈ !{{0} | {IGame.up + IGame.star}} := by game_cmp
  simpa [two_nsmul, gameFromOptions, up, star] using Game.mk_eq h

/-- If the translated options dominate the two moves in `2 • up`, translating all the
options by `2 • up` translates the value of the presented game by the same amount. -/
theorem gameFromOptions_translate_two_up {L R : List Game.{0}}
    (hL : ∃ l ∈ L, gameFromOptions L R ≤ l + 2 • up)
    (hR : ∃ r ∈ R, r + up ≤ gameFromOptions L R + star) :
    gameFromOptions (L.map (· + 2 • up)) (R.map (· + 2 • up)) = gameFromOptions L R + 2 • up := by
  let G := gameFromOptions L R
  let L₂ := L.map (· + 2 • up)
  let R₂ := R.map (· + 2 • up)
  change gameFromOptions L₂ R₂ = G + 2 • up
  have hsum : G + 2 • up = gameFromOptions (L₂ ++ [G]) (R₂ ++ [G + (up + star)]) := by
    conv_lhs => rw [two_up_presentation]
    dsimp only [G]
    rw [gameFromOptions_add, ← two_up_presentation]
    simp [L₂, R₂]
  obtain ⟨l, hl, hle⟩ := hL
  obtain ⟨r, hr, hre⟩ := hR
  have hr₂ : r + 2 • up ≤ G + (up + star) := by
    simpa [G, two_nsmul, add_assoc, add_left_comm, add_comm] using add_le_add_right hre up
  rw [hsum]
  apply le_antisymm <;> apply gameFromOptions_le_of_domination
  · exact fun x hx ↦ ⟨x, List.mem_append_left _ hx, le_rfl⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨x, hx, le_rfl⟩
    · obtain rfl : x = G + (up + star) := by simpa using hx
      exact ⟨r + 2 • up, List.mem_map_of_mem hr, hr₂⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨x, hx, le_rfl⟩
    · obtain rfl : x = G := by simpa using hx
      exact ⟨l + 2 • up, List.mem_map_of_mem hl, hle⟩
  · exact fun x hx ↦ ⟨x, List.mem_append_left _ hx, le_rfl⟩

end Xxoxxo

end
