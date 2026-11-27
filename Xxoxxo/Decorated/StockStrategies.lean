/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Comparison

/-! # Evaluation and completeness of the bounded stock game -/

@[expose] public section

namespace Xxoxxo.Decorated.StockGame

open Affine

variable {I N : Type*} [DecidableEq I] [DecidableEq N] (P : StockGame I N)

private def remainingRank (s : List (Slot I N)) : ℕ :=
  (s.map (P.arena.rank ∘ P.node)).sum

/-- A successful strategy for the capped game can always fit in the total rank plus one.
In particular testing at the stated depth imposes no additional restriction. -/
theorem passes_rank_iff (base : Game.{0}) (wild : Finset I) (winner turn : Player)
    (s : List (Slot I N)) (fuel : ℕ)
    (h : (s.map (P.arena.rank ∘ P.node)).sum < fuel) :
    P.Passes base wild winner fuel turn s ↔ ∃ depth, P.Passes base wild winner depth turn s := by
  change P.remainingRank s < fuel at h
  refine ⟨fun hh => ⟨fuel, hh⟩, ?_⟩
  intro ⟨depth, pass⟩
  induction fuel generalizing depth turn s with
  | zero => omega
  | succ fuel ih =>
    cases depth with
    | zero => exact False.elim pass
    | succ depth =>
      let good (d : ℕ) (m : StockMove I N) : Prop := match m with
        | .settle q => Wins winner (-turn) (P.payoff base s q)
        | .play z t => P.Passes base wild winner d (-turn) (advance s z t)
      have transfer (m : StockMove I N) (hm : m ∈ P.choices s turn) :
          good depth m → good fuel m := by
        cases m with
        | settle => exact id
        | play z t =>
          obtain ⟨hz, ht⟩ := P.play_mem_choices.mp hm
          have hr : P.remainingRank (advance s z t) < P.remainingRank s :=
            P.rank_advance hz ht
          exact ih (-turn) (advance s z t) (by omega) depth
      obtain ⟨hlive, hp⟩ := pass
      refine ⟨hlive, ?_⟩
      by_cases he : turn = winner
      · rw [ite_eq_left he] at hp ⊢
        obtain ⟨m, hm, hgood⟩ := hp
        exact ⟨m, hm, transfer m hm hgood⟩
      · rw [ite_eq_right he] at hp ⊢
        exact fun m hm => transfer m hm (hp m hm)

/-- A Boolean evaluator for the capped symbolic game, with a supplied outcome test
for settlement. The outcome test receives the next player and the current list of slots. -/
def checkPasses (settles : Player → List (Slot I N) → N → Bool)
    (wild : List I) (winner : Player) : ℕ → Player → List (Slot I N) → Bool
  | 0, _, _ => false
  | fuel + 1, turn, s =>
    (wild.all fun i => s.contains (.fresh i)) &&
    let good (m : StockMove I N) := match m with
      | .settle q => settles (-turn) s q
      | .play z t => checkPasses settles wild winner fuel (-turn) (advance s z t)
    if turn = winner then (P.choices s turn).any good else (P.choices s turn).all good

/-- The Boolean stock evaluator is exact when its settlement tests are exact. -/
theorem checkPasses_iff (base : Game.{0})
    (settles : Player → List (Slot I N) → N → Bool) (wild : List I) (winner : Player)
    (correct : ∀ turn s q, settles turn s q = true ↔ Wins winner turn (P.payoff base s q))
    (fuel : ℕ) (turn : Player) (s : List (Slot I N)) :
    P.checkPasses settles wild winner fuel turn s = true ↔
      P.Passes base wild.toFinset winner fuel turn s := by
  induction fuel generalizing turn s with
  | zero => simp [checkPasses, Passes]
  | succ fuel ih =>
    simp only [checkPasses, Passes, Bool.and_eq_true, List.all_eq_true, List.mem_toFinset,
      List.contains_iff_mem]
    apply and_congr_right
    intro _
    by_cases he : turn = winner <;> simp only [he, ite_true, ite_false]
    · simp only [List.any_eq_true]
      refine exists_congr (fun m => and_congr_right fun _ => ?_)
      cases m <;> simp only [correct, ih]
    · simp only [List.all_eq_true]
      refine forall_congr' (fun m => imp_congr_right fun _ => ?_)
      cases m <;> simp only [correct, ih]

/-- When the ordinary stock sizes are exact, the bounded test is complete for the
genuine comparison position. There is then no declared loss for touching all copies. -/
theorem passes_exact_stock_iff (base : Game.{0}) (winner turn : Player) (s : List (Slot I N))
    (fuel : ℕ) (h : (s.map (P.arena.rank ∘ P.node)).sum < fuel) :
    P.Passes base ∅ winner fuel turn s ↔ Wins winner turn (P.actual base s []).value := by
  refine ⟨fun hp => P.passes_sound base ∅ winner fuel turn s hp [] (by simp), ?_⟩
  change P.remainingRank s < fuel at h
  intro win
  induction fuel generalizing turn s with
  | zero => omega
  | succ fuel ih =>
    refine ⟨by simp, ?_⟩
    rw [Cut.wins_iff] at win
    let good (m : StockMove I N) : Prop := match m with
      | .settle q => Wins winner (-turn) (P.payoff base s q)
      | .play z t => P.Passes base ∅ winner fuel (-turn) (advance s z t)
    have follow (m : StockMove I N) (hm : m ∈ P.choices s turn)
        (hw : Wins winner (-turn) (P.result base s [] m)) : good m := by
      cases m with
      | settle => exact hw
      | play z t =>
        obtain ⟨hz, ht⟩ := P.play_mem_choices.mp hm
        have hr : P.remainingRank (advance s z t) < P.remainingRank s := P.rank_advance hz ht
        exact ih (-turn) (advance s z t) (by omega) hw
    by_cases he : turn = winner
    · rw [ite_eq_left he] at win ⊢
      obtain ⟨g, hg, hw⟩ := win
      obtain ⟨m, hm, rfl⟩ := (P.mem_actual_options _ _ _ (by simp) _ _).mp hg
      exact ⟨m, hm, follow m hm hw⟩
    · rw [ite_eq_right he] at win ⊢
      intro m hm
      exact follow m hm (win _ ((P.mem_actual_options _ _ _ (by simp) _ _).mpr ⟨m, hm, rfl⟩))

end Xxoxxo.Decorated.StockGame

end
