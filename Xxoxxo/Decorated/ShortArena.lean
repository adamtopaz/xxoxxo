/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Comparison
import Mathlib.Data.Set.Finite.Basic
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

/-- A short game with its chosen presentation. -/
abbrev ShortForm := {g : IGame.{0} // IGame.Short g}

namespace ShortForm

/-- The Conway value of the presented game. -/
@[expose] def value (g : ShortForm) : Game.{0} := Game.mk g.val

/-- Negate a short game by negating its presentation. -/
@[expose] def neg (g : ShortForm) : ShortForm :=
  ⟨-g.val, @IGame.Short.neg g.val g.property⟩

@[simp] theorem value_neg (g : ShortForm) : g.neg.value = -g.value := Game.mk_neg _

/-- Enumerate the finite move set of the chosen player on the given game form. -/
def moves (g : ShortForm) (p : Player) : List ShortForm :=
  let hs := @IGame.Short.finite_moves p g.val g.property
  hs.toFinset.attach.toList.map fun h =>
    ⟨h.val, @IGame.Short.of_mem_moves g.val h.val g.property p (hs.mem_toFinset.mp h.property)⟩

@[simp] theorem mem_moves (g h : ShortForm) (p : Player) :
    h ∈ g.moves p ↔ h.val ∈ g.val.moves p := by
  unfold moves
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨h', heq⟩
    have hv := congrArg Subtype.val heq
    rw [← hv]
    exact (Set.Finite.mem_toFinset _).mp h'.property
  · intro hh
    exact ⟨⟨h.val, (Set.Finite.mem_toFinset _).mpr hh⟩, Subtype.ext rfl⟩

/-- Count the finitely many proper subpositions reachable from this form. -/
def rank (g : ShortForm) : ℕ :=
  (@IGame.Short.finite_setOfPred_subposition g.val g.property).toFinset.card

theorem rank_lt_of_move {g h : ShortForm} {p : Player} (hh : h ∈ g.moves p) :
    h.rank < g.rank := by
  have hsub : IGame.Subposition h.val g.val :=
    IGame.Subposition.of_mem_moves ((mem_moves g h p).mp hh)
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro n hn
    exact (Set.Finite.mem_toFinset _).mpr (((Set.Finite.mem_toFinset _).mp hn).trans hsub)
  · intro he
    have hm : h.val ∈ (@IGame.Short.finite_setOfPred_subposition g.val g.property).toFinset :=
      (Set.Finite.mem_toFinset _).mpr hsub
    rw [← he] at hm
    exact IGame.Subposition.irrefl _ ((Set.Finite.mem_toFinset _).mp hm)

private theorem options_forget (x : ShortForm) (p : Player) :
    optionSet ((x.moves p).map Subtype.val) = x.val.moves p := by
  ext y
  rw [mem_optionSet, List.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (mem_moves x h p).mp hh
  · intro hy
    let g : ShortForm := ⟨y, @IGame.Short.of_mem_moves x.val y x.property p hy⟩
    exact ⟨g, (mem_moves x g p).mpr hy, rfl⟩

/-- The game value is recovered from the two enumerated option lists. -/
theorem value_eq_options (x : ShortForm) :
    x.value = gameFromOptions ((x.moves .left).map value) ((x.moves .right).map value) := by
  have h := gameFromOptions_map_mk ((x.moves .left).map Subtype.val)
    ((x.moves .right).map Subtype.val)
  unfold value
  simpa only [List.map_map, Function.comp_def, options_forget, IGame.ofSets_moves'] using h.symm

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
