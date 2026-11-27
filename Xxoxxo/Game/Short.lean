/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game
import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Subgroup.Order

/-! # Short values inside the Conway game group

A value is short when *some* presentation is short. This distinction matters for
operations on the quotient, where the chosen representative need not be finite.
-/

public noncomputable section

namespace Xxoxxo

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

/-- The subgroup consisting of values with a short presentation. -/
@[expose] def shortValues : AddSubgroup Game.{0} where
  carrier := Set.range ShortForm.value
  zero_mem' := ⟨⟨0, inferInstance⟩, Game.mk_zero⟩
  add_mem' := by
    rintro _ _ ⟨⟨g, hg⟩, rfl⟩ ⟨⟨h, hh⟩, rfl⟩
    exact ⟨⟨g + h, @IGame.Short.add g h hg hh⟩, Game.mk_add g h⟩
  neg_mem' := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g.neg, g.value_neg⟩

/-- Short games modulo equality of Conway values. -/
abbrev ShortValue := ↥shortValues

/-- Pass from a short presentation to its value in the short-game group. -/
@[expose] def ShortForm.toShortValue (g : ShortForm) : ShortValue :=
  ⟨g.value, ⟨g, rfl⟩⟩

/-- A chosen short presentation for a quotient value known to be short. -/
def ShortValue.presentation (v : ShortValue) : ShortForm := Classical.choose v.property

@[simp] theorem ShortValue.presentation_value (v : ShortValue) : v.presentation.value = v.val :=
  Classical.choose_spec v.property

end Xxoxxo
end
