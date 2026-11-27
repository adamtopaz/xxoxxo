/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.CutPlay
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel

/-!
# The bounded stock comparison game

Ordinary components are described by a finite-branching, ranked move graph. A slot holds
an untouched copy of a negative increment or a current follower. Even a follower of value
zero occupies its used slot. A cut move ends the symbolic part of play.
-/

@[expose] public section

namespace Xxoxxo.Decorated

open Affine

universe u v

/-- A short-game presentation with finite option lists and strictly decreasing move rank. -/
structure Arena (N : Type u) where
  moves : N → Player → List N
  rank : N → ℕ
  decreases : ∀ n p h, h ∈ moves n p → rank h < rank n
  value : N → Game.{0}
  equation : ∀ n, value n = gameFromOptions
    ((moves n .left).map value) ((moves n .right).map value)

/-- Either a distinguishable current follower or a fresh copy of a specified kind. -/
inductive Slot (I : Type v) (N : Type u)
  | fresh (i : I)
  | active (n : N)
  deriving DecidableEq, Repr

/-- A cut move settles the comparison. An ordinary move changes one slot. -/
inductive StockMove (I : Type v) (N : Type u)
  | settle (q : N)
  | play (s : Slot I N) (h : N)
  deriving DecidableEq, Repr

/-- The two untranslated option lists and a chosen presentation of each negative increment. -/
structure StockGame (I : Type v) (N : Type u) where
  arena : Arena N
  terminal : Player → List N
  reserve : I → N

namespace StockGame

variable {I : Type v} {N : Type u} (P : StockGame I N)

def node : Slot I N → N
  | .fresh i => P.reserve i
  | .active n => n

/-- Present any pair of lists of arena nodes as a cut. -/
def cutOf (moves : Player → List N) : Cut :=
  ⟨(moves .left).map P.arena.value, (moves .right).map P.arena.value⟩

theorem options_cutOf (moves : Player → List N) (p : Player) :
    (P.cutOf moves).options p = (moves p).map P.arena.value := by cases p <;> rfl

/-- The slot holds the negative game, so an untouched slot cancels its own increment. -/
noncomputable def increment (i : I) : Game.{0} := - P.arena.value (P.reserve i)

/-- Sum of the ordinary components currently on the board. -/
noncomputable def balance (s : List (Slot I N)) : Game.{0} :=
  (s.map (P.arena.value ∘ P.node)).sum

/-- Total positive-side contribution of a stock of increment copies. -/
noncomputable def stockValue (is : List I) : Game.{0} := (is.map P.increment).sum

/-- Enumeration of legal pre-cut moves, including all moves in used followers. -/
def choices (s : List (Slot I N)) (p : Player) : List (StockMove I N) :=
  (P.terminal p).map .settle ++
    s.flatMap fun z ↦ ((P.arena.moves (P.node z) p).map (.play z))

@[simp] theorem settle_mem_choices {s : List (Slot I N)} {p : Player} {q : N} :
    .settle q ∈ P.choices s p ↔ q ∈ P.terminal p := by simp [choices]

@[simp] theorem play_mem_choices {s : List (Slot I N)} {p : Player} {z : Slot I N} {h : N} :
    .play z h ∈ P.choices s p ↔ z ∈ s ∧ h ∈ P.arena.moves (P.node z) p := by simp [choices]

variable [DecidableEq I] [DecidableEq N]

/-- Mark the touched slot as used even when its new follower is terminal. -/
def advance (s : List (Slot I N)) (z : Slot I N) (h : N) : List (Slot I N) :=
  .active h :: s.erase z

/-- Each ordinary move strictly reduces the total remaining rank. -/
theorem rank_advance {s : List (Slot I N)} {z : Slot I N} {h : N} {p : Player}
    (hz : z ∈ s) (hm : h ∈ P.arena.moves (P.node z) p) :
    ((advance s z h).map (P.arena.rank ∘ P.node)).sum < (s.map (P.arena.rank ∘ P.node)).sum := by
  rw [← List.sum_map_erase (P.arena.rank ∘ P.node) hz]
  exact Nat.add_lt_add_right (P.arena.decreases _ _ _ hm) _

/-- After a cut move, cancel all unrepresented untouched copies. The remaining balance includes
the anchor, the followers that have been used, and any untouched copies in the finite stock. -/
noncomputable def payoff (base : Game.{0}) (s : List (Slot I N)) (q : N) : Game.{0} :=
  P.arena.value q + base + P.balance s

/-- A finite strategy tree. Every live large stock must still have a fresh representative.
Fuel bounds its depth, with one extra level for a terminal cut move or normal-play ending. -/
def Passes (base : Game.{0}) (wild : Finset I) (winner : Player) :
    ℕ → Player → List (Slot I N) → Prop
  | 0, _, _ => False
  | fuel + 1, turn, s =>
    (∀ i ∈ wild, Slot.fresh i ∈ s) ∧
    let good : StockMove I N → Prop := fun m ↦ match m with
      | .settle q => Wins winner (-turn) (P.payoff base s q)
      | .play z h => Passes base wild winner fuel (-turn) (advance s z h)
    if turn = winner then ∃ m ∈ P.choices s turn, good m
    else ∀ m ∈ P.choices s turn, good m

/-- Actual play may have arbitrarily many extra untouched copies in large stocks. -/
noncomputable def actual (base : Game.{0}) (s : List (Slot I N)) (extra : List I) : Cut :=
  ((P.cutOf P.terminal).translate (base + P.stockValue extra)).withComponents
    ((s ++ extra.map Slot.fresh).map (fun z ↦ P.cutOf (P.arena.moves (P.node z))))

omit [DecidableEq I] [DecidableEq N] in
private theorem total_components (s : List (Slot I N)) :
    Cut.total (s.map (fun z ↦ P.cutOf (P.arena.moves (P.node z)))) = P.balance s := by
  simp [Cut.total, balance, List.map_map, Function.comp_def, cutOf, Cut.value, ← P.arena.equation]

omit [DecidableEq I] [DecidableEq N] in
theorem balance_extra (s : List (Slot I N)) (extra : List I) :
    P.balance (s ++ extra.map Slot.fresh) = P.balance s - P.stockValue extra := by
  have h : (extra.map (fun i ↦ P.arena.value (P.reserve i))).sum = - P.stockValue extra := by
    induction extra with
    | nil => simp [stockValue]
    | cons i is ih =>
      change P.arena.value (P.reserve i) + (is.map (fun i ↦ P.arena.value (P.reserve i))).sum =
        -(P.increment i + P.stockValue is)
      rw [ih, neg_add, increment, neg_neg]
  simpa [balance, List.map_map, Function.comp_def, node, sub_eq_add_neg] using
    congrArg ((s.map (P.arena.value ∘ P.node)).sum + ·) h

omit [DecidableEq I] [DecidableEq N] in
theorem actual_value (base : Game.{0}) (s : List (Slot I N)) (extra : List I) :
    (P.actual base s extra).value =
      ((P.cutOf P.terminal).translate (base + P.stockValue extra)).value +
        P.balance s - P.stockValue extra := by
  rw [actual, Cut.value_withComponents, total_components, balance_extra]
  abel

private theorem balance_advance {s : List (Slot I N)} {z : Slot I N} (hz : z ∈ s) (h : N) :
    P.balance (advance s z h) = P.balance s - P.arena.value (P.node z) + P.arena.value h := by
  unfold balance
  rw [← List.sum_map_erase (P.arena.value ∘ P.node) hz]
  simp [advance, node, add_comm]

/-- The genuine value left by a symbolic move, with the extra stock kept explicit. -/
noncomputable def result (base : Game.{0}) (s : List (Slot I N)) (extra : List I) :
    StockMove I N → Game.{0}
  | .settle q => P.payoff base s q
  | .play z h => (P.actual base (advance s z h) extra).value

/-- At a live bounded position, the genuine option values are exactly those of symbolic moves.
All extra copies have a fresh representative and may be interchanged with it. -/
theorem mem_actual_options (base : Game.{0}) (s : List (Slot I N)) (extra : List I)
    (live : ∀ i ∈ extra, Slot.fresh i ∈ s) (turn : Player) (g : Game.{0}) :
    g ∈ (P.actual base s extra).options turn ↔
      ∃ m ∈ P.choices s turn, g = P.result base s extra m := by
  rw [actual, Cut.mem_options_withComponents, total_components, balance_extra]
  simp only [Cut.options_translate, options_cutOf, List.mem_map, List.mem_append]
  constructor
  · rintro (⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, _, hmem, rfl⟩)
    · exact ⟨.settle q, (P.settle_mem_choices).mpr hq, by unfold result payoff; abel_nf⟩
    · rw [options_cutOf, List.mem_map] at hmem
      obtain ⟨h, hh, rfl⟩ := hmem
      have hs : z ∈ s := by
        rcases hz with hs | ⟨i, hi, rfl⟩
        · exact hs
        · exact live i hi
      refine ⟨.play z h, P.play_mem_choices.mpr ⟨hs, hh⟩, ?_⟩
      rw [result, actual_value, balance_advance _ hs]
      rw [show (P.cutOf (P.arena.moves (P.node z))).value = P.arena.value (P.node z) from
        (P.arena.equation _).symm]
      abel
  · rintro ⟨m, hm, rfl⟩
    cases m with
    | settle q =>
      refine Or.inl ⟨_, ⟨_, ⟨q, P.settle_mem_choices.mp hm, rfl⟩, rfl⟩, ?_⟩
      unfold result payoff
      abel_nf
    | play z h =>
      obtain ⟨hz, hh⟩ := P.play_mem_choices.mp hm
      refine Or.inr ⟨_, ⟨z, Or.inl hz, rfl⟩, P.arena.value h, ?_, ?_⟩
      · rw [options_cutOf]
        exact List.mem_map_of_mem hh
      · rw [result, actual_value, balance_advance _ hz]
        rw [show (P.cutOf (P.arena.moves (P.node z))).value = P.arena.value (P.node z) from
          (P.arena.equation _).symm]
        abel

/-- A winning finite strategy works for every collection of extra copies from its large stocks. -/
theorem passes_sound (base : Game.{0}) (wild : Finset I) (winner : Player) (fuel : ℕ)
    (turn : Player) (s : List (Slot I N)) (hwin : P.Passes base wild winner fuel turn s)
    (extra : List I) (hextra : ∀ i ∈ extra, i ∈ wild) :
    Wins winner turn (P.actual base s extra).value := by
  induction fuel generalizing s turn with
  | zero => exact False.elim hwin
  | succ fuel ih =>
    obtain ⟨hlive, hplay⟩ := hwin
    rw [Cut.wins_iff]
    have live := fun i hi ↦ hlive i (hextra i hi)
    by_cases ht : turn = winner <;> simp only [ht, ite_true, ite_false] at hplay ⊢
    · obtain ⟨m, hm, hw⟩ := hplay
      refine ⟨_, (P.mem_actual_options _ _ _ live _ _).mpr ⟨m, hm, rfl⟩, ?_⟩
      cases m with
      | settle q => exact hw
      | play z h => exact ih _ _ hw
    · intro g hg
      obtain ⟨m, hm, rfl⟩ := (P.mem_actual_options _ _ _ live _ _).mp hg
      specialize hplay m hm
      cases m with
      | settle q => exact hplay
      | play z h => exact ih _ _ hplay

end StockGame
end Xxoxxo.Decorated
end
