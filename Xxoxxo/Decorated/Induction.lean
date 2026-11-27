/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Comparison
public import Xxoxxo.Decorated.Comparison
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Reference comparisons for recursive families

Each reference has its own finite vector of increments. The middle comparison is uniform
over the stock. The outer two inequalities can be proved separately for each board.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated

open Affine StockGame

/-- A comparison problem attached to one reference, with its own dimension and increments. -/
structure Reference where
  dimension : ℕ
  anchor : Game.{0}
  cut : Cut
  step : Fin dimension → Game.{0}

/-- The total value of the copies at a reference. -/
def Reference.shift (b : Reference) (m : Fin b.dimension → ℕ) : Game.{0} :=
  ((copies Finset.univ.toList m).map b.step).sum

/-- The middle inequality at a reference. A bounded strategy or direct domination proves it. -/
def Reference.Verified (b : Reference) (p : Player) : Prop :=
  ∀ m, ComparisonFor p (b.anchor + b.shift m) (b.cut.translate (b.shift m)).value

/-- A successful finite strategy table verifies the whole reference. -/
theorem StockGame.verified_reference {N : Type*} [DecidableEq N] {d : ℕ}
    (P : StockGame (Fin d) N) (main : N) (B : Fin d → ℕ+) (winner : Player)
    (test : ∀ c : (i : Fin d) → Fin ((B i : ℕ) + 1),
      let stock := copies Finset.univ.toList (fun i ↦ (c i).val)
      let wild := Finset.univ.filter (fun i ↦ (c i).val = (B i : ℕ))
      ∃ fuel, P.Passes (P.stockValue stock) wild winner fuel (-winner)
        (.active main :: stock.map Slot.fresh)) :
    (Reference.mk d (-P.arena.value main) (P.cutOf P.terminal) P.increment).Verified winner :=
  P.bounded_comparison main B winner test

/-- References compare the proposal with its own cut. The well-founded move rule then
compares that cut with the actual game, using induction on every follower in the move. -/
theorem comparison_of_references {State Ref : Type*} (M : MoveSystem State)
    {C G : State → Game.{0}} (actual : ∀ x, G x = (M.cut G x).value)
    (p : Player) (exceptions : Finset State) (references : Finset Ref) (R : Ref → Reference)
    (base : ∀ x ∈ exceptions, ComparisonFor p (C x) (G x))
    (check : ∀ b ∈ references, (R b).Verified p)
    (cover : ∀ x, x ∉ exceptions → ∃ b ∈ references, ∃ m,
      ComparisonFor p (C x) ((R b).anchor + (R b).shift m) ∧
      ComparisonFor p ((R b).cut.translate ((R b).shift m)).value (M.cut C x).value)
    (x : State) : ComparisonFor p (C x) (G x) := by
  classical
  induction x using M.wellFounded.induction with
  | h x ih =>
    by_cases hx : x ∈ exceptions
    · exact base x hx
    obtain ⟨b, hb, m, outer, inner⟩ := cover x hx
    have mid := check b hb m
    rw [actual x]
    cases p with
    | left => exact ((outer.trans mid).trans inner).trans (M.cut_value_mono x ih)
    | right => exact (M.cut_value_mono x ih).trans ((inner.trans mid).trans outer)

end Xxoxxo.Decorated
end
