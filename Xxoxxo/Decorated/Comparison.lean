/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Stock
public import Xxoxxo.Affine.Multiplicity
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.PNat.Defs
import Mathlib.Tactic.Abel

/-!
# Comparison from finitely many stock classes

A coordinate below its cutoff is exact. At the cutoff, the symbolic game represents every
larger stock as well. The initial position has one ordinary anchor and fresh stock only.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated.StockGame

open Affine

universe u v
variable {I : Type v} {N : Type u} (P : StockGame I N)

private theorem value_copies (kinds : List I) (m : I → ℕ) :
    P.stockValue (copies kinds m) = (kinds.map (fun i ↦ m i • P.increment i)).sum := by
  induction kinds with
  | nil => simp [copies, stockValue]
  | cons i is ih =>
    simpa [copies, stockValue, List.sum_replicate] using
      congrArg ((m i • P.increment i) + ·) ih

/-- The comparison witnessed by the designated player winning when the opponent opens. -/
def ComparisonFor (winner : Player) (A G : Game.{0}) : Prop :=
  winner.cases (A ≤ G) (G ≤ A)

variable [DecidableEq I] [DecidableEq N]

private theorem initial_sound (winner : Player) (main : N) (stock extra : List I)
    (wild : Finset I) (fuel : ℕ) (hextra : ∀ i ∈ extra, i ∈ wild)
    (win : P.Passes (P.stockValue stock) wild winner fuel (-winner)
      (.active main :: stock.map Slot.fresh)) :
    ComparisonFor winner (-P.arena.value main + (P.stockValue stock + P.stockValue extra))
      ((P.cutOf P.terminal).translate (P.stockValue stock + P.stockValue extra)).value := by
  have h := P.passes_sound _ _ _ _ _ _ win extra hextra
  have hb := P.balance_extra [Slot.active main] stock
  have hb' : P.balance (.active main :: stock.map Slot.fresh) =
      P.arena.value main - P.stockValue stock := by simpa [balance, node] using hb
  rw [P.actual_value, hb'] at h
  let g := ((P.cutOf P.terminal).translate (P.stockValue stock + P.stockValue extra)).value
  have he : g + (P.arena.value main - P.stockValue stock) - P.stockValue extra =
      g - (-P.arena.value main + (P.stockValue stock + P.stockValue extra)) := by abel
  cases winner with
  | left =>
    change 0 ≤ g + _ - _ at h
    exact sub_nonneg.mp (he ▸ h)
  | right =>
    change g + _ - _ ≤ 0 at h
    exact sub_nonpos.mp (he ▸ h)

/-- For each coordinate, test its exact stocks below the positive cutoff and one large-stock
class at that cutoff. Winning in the appropriate direction proves comparison at every vector. -/
theorem bounded_comparison [Fintype I] (main : N) (B : I → ℕ+)
    (winner : Player)
    (test : ∀ c : (i : I) → Fin ((B i : ℕ) + 1),
      let stock := copies Finset.univ.toList (fun i ↦ (c i).val)
      let wild := Finset.univ.filter (fun i ↦ (c i).val = (B i : ℕ))
      ∃ fuel, P.Passes (P.stockValue stock) wild winner fuel (-winner)
        (.active main :: stock.map Slot.fresh))
    (m : I → ℕ) :
    let S := P.stockValue (copies Finset.univ.toList m)
    ComparisonFor winner (-P.arena.value main + S) ((P.cutOf P.terminal).translate S).value := by
  let c : (i : I) → Fin ((B i : ℕ) + 1) := fun i ↦ ⟨min (m i) (B i), by omega⟩
  let kinds := (Finset.univ : Finset I).toList
  let extra := copies kinds (fun i ↦ m i - B i)
  let stock := copies kinds (fun i ↦ (c i).val)
  obtain ⟨fuel, h⟩ := test c
  have h' := P.initial_sound winner main stock extra _ fuel (by
    intro i hi
    have hi' := (mem_copies.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
    omega) h
  have hs : P.stockValue stock + P.stockValue extra = P.stockValue (copies kinds m) := by
    simp only [stock, extra, value_copies]
    induction kinds with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons] at *
      rw [add_add_add_comm, ih, ← add_nsmul]
      congr 2
      dsimp [c]
      omega
  rw [hs] at h'
  exact h'

/-- The required finite games have a predetermined depth. Each move before settlement lowers
the sum of the ranks of the slots, so the initial sum plus one allows every possible play. -/
theorem comparison_of_finite_tests [Fintype I] (main : N) (B : I → ℕ+) (winner : Player)
    (test : ∀ c : (i : I) → Fin ((B i : ℕ) + 1),
      let stock := copies Finset.univ.toList (fun i ↦ (c i).val)
      let wild := Finset.univ.filter (fun i ↦ (c i).val = (B i : ℕ))
      let s := Slot.active main :: stock.map Slot.fresh
      P.Passes (P.stockValue stock) wild winner ((s.map (P.arena.rank ∘ P.node)).sum + 1)
        (-winner) s)
    (m : I → ℕ) :
    let S := P.stockValue (copies Finset.univ.toList m)
    ComparisonFor winner (-P.arena.value main + S) ((P.cutOf P.terminal).translate S).value :=
  P.bounded_comparison main B winner (fun c ↦ ⟨_, test c⟩) m

end Xxoxxo.Decorated.StockGame
end
