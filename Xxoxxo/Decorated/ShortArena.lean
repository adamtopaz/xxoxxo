/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Comparison
public import Xxoxxo.Game.Short
import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Bounded comparisons for ordinary short games

The arena keeps the chosen game form at every node. Its options are the
finite Left and Right move sets from CombinatorialGames, and its rank counts
proper followers.
-/

public noncomputable section

namespace Xxoxxo.Decorated

open Affine
open scoped BigOperators

export Xxoxxo (ShortForm)

namespace ShortForm
export Xxoxxo.ShortForm (value neg value_neg moves mem_moves rank rank_lt_of_move value_eq_options
  toShortValue)
end ShortForm

/-- The arena of all short presentations, with options and subpositions from CombinatorialGames. -/
@[expose] def shortArena : Arena ShortForm where
  moves := ShortForm.moves
  rank := ShortForm.rank
  decreases _ _ _ := ShortForm.rank_lt_of_move
  value := ShortForm.value
  equation := ShortForm.value_eq_options

/-- A stock comparison built from the chosen cut and presentations of its increments. -/
@[expose] def shortStock {I : Type*} (K : I → ShortForm) (L R : List ShortForm) :
    StockGame I ShortForm where
  arena := shortArena
  terminal := Player.cases L R
  reserve i := (K i).neg

@[simp] theorem shortStock_increment {I : Type*} (K : I → ShortForm) (L R : List ShortForm)
    (i : I) : (shortStock K L R).increment i = (K i).value := by
  change -(K i).neg.value = (K i).value
  rw [ShortForm.value_neg, neg_neg]

private theorem stockValue_eq_sum {I : Type*} (K : I → ShortForm) (L R : List ShortForm)
    (kinds : List I) (m : I → ℕ) :
    (shortStock K L R).stockValue (copies kinds m) =
      (kinds.map fun i => m i • (K i).value).sum := by
  induction kinds with
  | nil => simp [copies, StockGame.stockValue]
  | cons i kinds ih =>
    have h : copies (i :: kinds) m = List.replicate (m i) i ++ copies kinds m := rfl
    rw [h]
    simp only [StockGame.stockValue, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, shortStock_increment, List.map_cons, List.sum_cons] at *
    rw [ih]

/-- Prove a uniform comparison directly from short presentations of the anchor,
increments and cut options. Test the finite capped stocks in the short-game arena. -/
theorem short_game_comparison_of_finite_tests {I : Type*} [DecidableEq I] [Fintype I]
    (A : ShortForm) (K : I → ShortForm) (L R : List ShortForm) (B : I → ℕ+)
    (winner : Player)
    (test :
      let P := shortStock K L R
      letI : DecidableEq ShortForm := Classical.decEq _
      ∀ c : (i : I) → Fin ((B i : ℕ) + 1),
        let stock := copies Finset.univ.toList (fun i => (c i).val)
        let wild := Finset.univ.filter (fun i => (c i).val = (B i : ℕ))
        let s := Slot.active A.neg :: stock.map Slot.fresh
        P.Passes (P.stockValue stock) wild winner ((s.map (P.arena.rank ∘ P.node)).sum + 1)
          (-winner) s)
    (m : I → ℕ) :
    let S := ∑ i, m i • (K i).value
    let cut : Cut := ⟨L.map ShortForm.value, R.map ShortForm.value⟩
    StockGame.ComparisonFor winner (A.value + S) (cut.translate S).value := by
  let : DecidableEq ShortForm := Classical.decEq _
  have h := (shortStock K L R).comparison_of_finite_tests A.neg B winner test m
  rw [stockValue_eq_sum, Finset.sum_map_toList] at h
  simpa [shortStock, shortArena, StockGame.cutOf, ShortForm.value_neg] using h

end Xxoxxo.Decorated

end
