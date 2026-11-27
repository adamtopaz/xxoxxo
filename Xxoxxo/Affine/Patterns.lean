/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board.Words
public import Xxoxxo.Game
import CombinatorialGames.Tactic.GameCmp

/-!
# Background words and increments

Three further backgrounds illustrate zero drift and one-sided drift. The cycle calculation
uses a fourth multiple of up in a presentation that is convenient for its witnesses.
-/

@[expose] public section

namespace Xxoxxo.Affine

/-- Two black stones followed by two white stones. -/
abbrev xxoo : Word := [.x, .x, .o, .o]

/-- Four black stones followed by two white stones. -/
abbrev xxxxoo : Word := [.x, .x, .x, .x, .o, .o]

/-- Three black stones followed by one white stone. -/
abbrev xxxo : Word := [.x, .x, .x, .o]

/-- Adjoin a Left option to zero and a Right option to the given game. -/
noncomputable def J (g : Game.{0}) : Game.{0} := gameFromOptions [0] [g]

/-- The explicit lower bound for a whole number of `xxxo` blocks. -/
noncomputable def xxxoBound (t : ℕ) : Game.{0} :=
  (if t % 2 = 1 then t else t - 1) • up + if t % 4 = 1 ∨ t % 4 = 2 then star else 0

/-- Moving twice in independent copies of star cancels. -/
theorem star_add_star : star + star = 0 := by
  have h : IGame.star.{0} + IGame.star ≈ 0 := by game_cmp
  exact Game.mk_eq h

/-- The chosen presentation of the increment for the one-sided bound. -/
theorem two_up_add_star_presentation : 2 • up + star = gameFromOptions [0] [up] := by
  have h : IGame.up.{0} + IGame.up + IGame.star ≈ !{{0} | {IGame.up}} := by game_cmp
  simpa [two_nsmul, up, star, gameFromOptions] using Game.mk_eq h

end Xxoxxo.Affine

end
