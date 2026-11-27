/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Comparison
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-!
# Direct domination as a two-ply stock strategy

An opening in the anchor can be mirrored in the cut. An opening in a fresh negative increment
can be answered by its domination witness. Thus the play settles on or before its second ply.
-/

public section

namespace Xxoxxo.Decorated.StockGame

open Affine

universe u v
variable {I : Type v} {N : Type u} [DecidableEq I] [DecidableEq N] (P : StockGame I N)

private theorem direct_strategy (winner : Player) (main : N) (stock : List I) (wild : Finset I)
    (large : ∀ i ∈ wild, 2 ≤
      (.active main :: stock.map Slot.fresh : List (Slot I N)).count (.fresh i))
    (settle : ∀ q ∈ P.terminal (-winner),
      Wins winner winner (P.arena.value q + P.arena.value main))
    (anchor : ∀ h ∈ P.arena.moves main (-winner), ∃ q ∈ P.terminal winner,
      Wins winner (-winner) (P.arena.value q + P.arena.value h))
    (fresh : ∀ i, ∀ h ∈ P.arena.moves (P.reserve i) (-winner), ∃ q ∈ P.terminal winner,
      Wins winner (-winner)
        (P.arena.value q + P.arena.value main - P.arena.value (P.reserve i) + P.arena.value h)) :
    P.Passes (P.stockValue stock) wild winner 2 (-winner)
      (.active main :: stock.map Slot.fresh) := by
  let s : List (Slot I N) := .active main :: stock.map Slot.fresh
  have hb : P.balance s = P.arena.value main - P.stockValue stock := by
    simpa [s, balance, node] using P.balance_extra [Slot.active main] stock
  have hl (i : I) (hi : i ∈ wild) : 2 ≤ s.count (.fresh i) := large i hi
  change P.Passes _ _ winner 2 (-winner) s
  refine ⟨fun i hi ↦ List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hl i hi)), ?_⟩
  simp only [Player.neg_ne_self, ite_false, neg_neg]
  intro m hm
  cases m with
  | settle q =>
    change Wins winner winner (P.arena.value q + P.stockValue stock + P.balance s)
    rw [hb, show P.arena.value q + P.stockValue stock +
      (P.arena.value main - P.stockValue stock) = P.arena.value q + P.arena.value main by abel]
    exact settle q (P.settle_mem_choices.mp hm)
  | play z h =>
    obtain ⟨hz, hh⟩ := P.play_mem_choices.mp hm
    refine ⟨?_, ?_⟩
    · intro i hi
      apply List.mem_cons_of_mem
      apply List.count_pos_iff.mp
      rw [List.count_erase]
      have := hl i hi
      split <;> omega
    · simp only [ite_true]
      have getReply : ∃ q ∈ P.terminal winner, Wins winner (-winner)
          (P.arena.value q + P.arena.value main - P.arena.value (P.node z) + P.arena.value h) := by
        cases z with
        | fresh i => exact fresh i h hh
        | active a =>
          obtain rfl : a = main := by simpa [s] using hz
          simpa [node] using anchor h hh
      obtain ⟨q, hq, hw⟩ := getReply
      refine ⟨.settle q, P.settle_mem_choices.mpr hq, ?_⟩
      change Wins winner (-winner)
        (P.arena.value q + P.stockValue stock + P.balance (advance s z h))
      rw [P.balance_advance hz, hb]
      convert hw using 1; abel

/-- If the chosen negative forms mirror the original options, a direct domination witness
supplies the bounded strategy with cutoff two. The statement handles either player. -/
theorem passes_of_direct_witness (winner : Player) (main : N) (K : I → Cut)
    (stock : List I) (wild : Finset I)
    (large : ∀ i ∈ wild, 2 ≤
      (.active main :: stock.map Slot.fresh : List (Slot I N)).count (.fresh i))
    (hmain : P.arena.value main = -(P.cutOf P.terminal).value)
    (hK : ∀ i, P.arena.value (P.reserve i) = -(K i).value)
    (mirror : ∀ h ∈ P.arena.moves main (-winner), ∃ q ∈ P.terminal winner,
      P.arena.value h = -P.arena.value q)
    (mirrorK : ∀ i h, h ∈ P.arena.moves (P.reserve i) (-winner) →
      ∃ a ∈ (K i).options winner, P.arena.value h = -a)
    (witness : ∀ i, winner.cases ((P.cutOf P.terminal).LowerWitness (K i))
      ((P.cutOf P.terminal).UpperWitness (K i))) :
    P.Passes (P.stockValue stock) wild winner 2 (-winner)
      (.active main :: stock.map Slot.fresh) := by
  let Q := P.cutOf P.terminal
  have hself := gameFromOptions_le_iff.mp (le_refl Q.value)
  apply P.direct_strategy winner main stock wild large
  · intro q hq
    rw [hmain, ← sub_eq_add_neg]
    cases winner with
    | left => exact fun h ↦ hself.2 _ (List.mem_map_of_mem hq) (sub_nonpos.mp h)
    | right => exact fun h ↦ hself.1 _ (List.mem_map_of_mem hq) (sub_nonneg.mp h)
  · intro h hh
    obtain ⟨q, hq, hv⟩ := mirror h hh
    refine ⟨q, hq, ?_⟩
    rw [hv, add_neg_cancel]
    cases winner <;> exact le_rfl
  · intro i h hh
    obtain ⟨a, ha, hv⟩ := mirrorK i h hh
    rw [hmain, hK, hv]
    cases winner with
    | left =>
      obtain ⟨l, hl, hle⟩ := witness i a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
      refine ⟨q, hq, ?_⟩
      change 0 ≤ _
      convert sub_nonneg.mpr hle using 1; abel
    | right =>
      obtain ⟨r, hr, hre⟩ := witness i a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      refine ⟨q, hq, ?_⟩
      change _ ≤ 0
      convert sub_nonpos.mpr hre using 1; abel

end Xxoxxo.Decorated.StockGame
end
