/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.StockSigns
import Xxoxxo.Decorated.Comparison
import Xxoxxo.Board.Symmetry
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The eight finite strategy games at the stock-three cutoff -/

namespace Xxoxxo.Decorated

open Affine

private inductive Position
  | zero | star | up | negUp | upper | negUpper | negAnchor
  deriving DecidableEq

private def positionMoves : Position → Player → List Position
  | .zero => Player.cases [] []
  | .star => Player.cases [.zero] [.zero]
  | .up => Player.cases [.zero] [.star]
  | .negUp => Player.cases [.star] [.zero]
  | .upper => Player.cases [.zero] [.up]
  | .negUpper => Player.cases [.negUp] [.zero]
  | .negAnchor => Player.cases [.star, .negUp] [.negUpper]

private def positionRank : Position → ℕ
  | .zero => 0
  | .star => 1
  | .up | .negUp => 2
  | .upper | .negUpper => 3
  | .negAnchor => 4

private noncomputable def positionValue : Position → Game.{0}
  | .zero => 0
  | .star => star
  | .up => up
  | .negUp => -up
  | .upper => 2 • up + star
  | .negUpper => -(2 • up + star)
  | .negAnchor => -stockAnchor

private theorem position_equation (s : Position) :
    positionValue s = gameFromOptions ((positionMoves s .left).map positionValue)
      ((positionMoves s .right).map positionValue) := by
  cases s
  · exact zero_eq_gameFromOptions
  · exact star_eq_gameFromOptions
  · exact up_eq_gameFromOptions
  · change -up = gameFromOptions [star] [0]
    rw [up_eq_gameFromOptions, neg_gameFromOptions]
    simp [neg_star]
  · exact two_up_add_star_presentation
  · change -(2 • up + star) = gameFromOptions [-up] [0]
    rw [two_up_add_star_presentation, neg_gameFromOptions]
    simp
  · change -stockAnchor = gameFromOptions [star, -up] [-(2 • up + star)]
    rw [stockAnchor, neg_gameFromOptions]
    simp [neg_star]

private def terminal : Player → List Position :=
  Player.cases [.upper] [.star, .up]

private noncomputable def exampleGame : StockGame Unit Position where
  arena := {
    moves := positionMoves
    rank := positionRank
    decreases := by intro n p h; cases n <;> cases p <;> cases h <;> decide
    value := positionValue
    equation := position_equation
  }
  terminal := terminal
  reserve := fun _ ↦ .negUp

private def slotPosition : Slot Unit Position → Position
  | .fresh _ => .negUp
  | .active p => p

private structure Residual where
  coefficient : ℤ
  bit : Bool
  anchors : ℕ

private noncomputable def bitValue (e : Bool) : Game.{0} := if e then star else 0

private noncomputable def Residual.value (r : Residual) : Game.{0} :=
  r.coefficient • up + bitValue r.bit - r.anchors • stockAnchor

private def Residual.add (r s : Residual) : Residual :=
  ⟨r.coefficient + s.coefficient, r.bit.xor s.bit, r.anchors + s.anchors⟩

private theorem Residual.value_add (r s : Residual) :
    (r.add s).value = r.value + s.value := by
  have hb : bitValue (r.bit.xor s.bit) = bitValue r.bit + bitValue s.bit := by
    cases r.bit <;> cases s.bit <;> simp [bitValue, star_add_star]
  simp only [Residual.add, Residual.value, add_zsmul, add_nsmul, hb, sub_eq_add_neg, neg_add]
  abel

private def positionResidual : Position → Residual
  | .zero => ⟨0, false, 0⟩
  | .star => ⟨0, true, 0⟩
  | .up => ⟨1, false, 0⟩
  | .negUp => ⟨-1, false, 0⟩
  | .upper => ⟨2, true, 0⟩
  | .negUpper => ⟨-2, true, 0⟩
  | .negAnchor => ⟨0, false, 1⟩

private theorem positionResidual_value (s : Position) :
    (positionResidual s).value = positionValue s := by
  cases s <;>
    norm_num [positionResidual, Residual.value, bitValue, positionValue,
      neg_add, neg_star, neg_zsmul, two_zsmul, two_nsmul, one_nsmul]
  ac_rfl

private def balanceResidual : List (Slot Unit Position) → Residual
  | [] => ⟨0, false, 0⟩
  | z :: s => (positionResidual (slotPosition z)).add (balanceResidual s)

private theorem balanceResidual_value (s : List (Slot Unit Position)) :
    (balanceResidual s).value = exampleGame.balance s := by
  induction s with
  | nil => simp [balanceResidual, Residual.value, bitValue, StockGame.balance]
  | cons z s ih =>
    rw [balanceResidual, Residual.value_add, positionResidual_value, ih]
    cases z <;> rfl

private def payoffResidual (stock : ℕ) (s : List (Slot Unit Position)) (q : Position) :
    Residual :=
  ((positionResidual q).add ⟨stock, false, 0⟩).add (balanceResidual s)

private theorem payoffResidual_value (stock : ℕ) (s : List (Slot Unit Position)) (q : Position) :
    (payoffResidual stock s q).value = exampleGame.payoff (stock • up) s q := by
  rw [payoffResidual, Residual.value_add, Residual.value_add, positionResidual_value,
    balanceResidual_value]
  simp [StockGame.payoff, exampleGame, Residual.value, bitValue]

private theorem residual_sub_barrier (r : Residual) (h : r.anchors ≤ 1) :
    r.value = r.coefficient • up - barrier (r.anchors == 1) r.bit := by
  rcases r with ⟨z, e, a⟩
  change a ≤ 1 at h
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals
    cases e <;>
      simp [Residual.value, bitValue, barrier, sub_eq_add_neg, neg_star, one_nsmul, add_assoc]

private def terminalWins (winner turn : Player) (r : Residual) : Bool :=
  decide (r.anchors ≤ 1) && match winner, turn with
  | .left, .left => decide (below (r.anchors == 1) r.bit < r.coefficient)
  | .left, .right => decide (above (r.anchors == 1) r.bit ≤ r.coefficient)
  | .right, .left => decide (r.coefficient ≤ below (r.anchors == 1) r.bit)
  | .right, .right => decide (r.coefficient < above (r.anchors == 1) r.bit)

private theorem terminalWins_sound (winner turn : Player) (r : Residual)
    (h : terminalWins winner turn r = true) : Wins winner turn r.value := by
  simp only [terminalWins, Bool.and_eq_true] at h
  rw [residual_sub_barrier r (of_decide_eq_true h.1)]
  obtain ⟨hAbove, hBelow⟩ := barrier_comparisons (r.anchors == 1) r.bit r.coefficient
  cases winner <;> cases turn
  · intro hn
    exact (not_lt_of_ge (hBelow.mp (sub_nonpos.mp hn))) (of_decide_eq_true h.2)
  · exact sub_nonneg.mpr (hAbove.mpr (of_decide_eq_true h.2))
  · exact sub_nonpos.mpr (hBelow.mpr (of_decide_eq_true h.2))
  · intro hn
    exact (not_lt_of_ge (hAbove.mp (sub_nonneg.mp hn))) (of_decide_eq_true h.2)

private def choices (s : List (Slot Unit Position)) (p : Player) :
    List (StockMove Unit Position) :=
  (terminal p).map .settle ++ s.flatMap fun z ↦ (positionMoves (slotPosition z) p).map (.play z)

private theorem choices_eq (s : List (Slot Unit Position)) (p : Player) :
    choices s p = exampleGame.choices s p := by
  have hs (z : Slot Unit Position) : slotPosition z = exampleGame.node z := by cases z <;> rfl
  unfold choices StockGame.choices
  simp only [hs]
  rfl

private def wildSet (wild : Bool) : Finset Unit :=
  if wild then {()} else ∅

private def simulate (stock : ℕ) (wild : Bool) (winner : Player) :
    ℕ → Player → List (Slot Unit Position) → Bool
  | 0, _, _ => false
  | fuel + 1, turn, s =>
    (!wild || s.contains (.fresh ())) &&
      let good : StockMove Unit Position → Bool := fun m ↦ match m with
        | .settle q => terminalWins winner (-turn) (payoffResidual stock s q)
        | .play z h => simulate stock wild winner fuel (-turn) (StockGame.advance s z h)
      if turn = winner then (choices s turn).any good else (choices s turn).all good

private theorem simulate_sound (stock : ℕ) (wild : Bool) (winner : Player)
    (fuel : ℕ) (turn : Player) (s : List (Slot Unit Position))
    (h : simulate stock wild winner fuel turn s = true) :
    exampleGame.Passes (stock • up) (wildSet wild) winner fuel turn s := by
  induction fuel generalizing turn s with
  | zero => simp [simulate] at h
  | succ fuel ih =>
    simp only [simulate, Bool.and_eq_true] at h
    refine ⟨?_, ?_⟩
    · cases wild
      · exact fun i hi ↦ (Finset.notMem_empty i hi).elim
      · intro i _
        cases i
        exact List.contains_iff_mem.mp h.1
    let good (m : StockMove Unit Position) : Bool := match m with
      | .settle q => terminalWins winner (-turn) (payoffResidual stock s q)
      | .play z t => simulate stock wild winner fuel (-turn) (StockGame.advance s z t)
    let succeeds (m : StockMove Unit Position) : Prop := match m with
      | .settle q => Wins winner (-turn) (exampleGame.payoff (stock • up) s q)
      | .play z t =>
        exampleGame.Passes (stock • up) (wildSet wild) winner fuel (-turn)
          (StockGame.advance s z t)
    have win (m : StockMove Unit Position) (hm : good m = true) : succeeds m := by
      cases m with
      | settle q =>
        change Wins winner (-turn) (exampleGame.payoff (stock • up) s q)
        rw [← payoffResidual_value]
        exact terminalWins_sound _ _ _ hm
      | play z t => exact ih _ _ hm
    by_cases hturn : turn = winner
    · have he := h.2
      rw [ite_eq_left hturn] at he
      change (choices s turn).any good = true at he
      obtain ⟨m, hm, hgood⟩ := List.any_eq_true.mp he
      rw [ite_eq_left hturn]
      refine ⟨m, choices_eq s turn ▸ hm, ?_⟩
      have hw := win m hgood
      cases m <;> exact hw
    · have he := h.2
      rw [ite_eq_right hturn] at he
      change (choices s turn).all good = true at he
      rw [ite_eq_right hturn]
      intro m hm
      have hw := win m (List.all_eq_true.mp he m ((choices_eq s turn).symm ▸ hm))
      cases m <;> exact hw

private def start (n : ℕ) : List (Slot Unit Position) :=
  .active .negAnchor :: List.replicate n (.fresh ())

set_option maxHeartbeats 4000000 in
-- Each closed computation explores a finite tree of rank at most 4 + 3 * 2.
private theorem eight_games (stock : Fin 4) (winner : Player) :
    simulate stock.val (stock.val == 3) winner 11 (-winner) (start stock.val) = true := by
  fin_cases stock <;> cases winner <;> decide

private theorem stockValue_replicate (n : ℕ) :
    exampleGame.stockValue (List.replicate n ()) = n • up := by
  simp [StockGame.stockValue, StockGame.increment, exampleGame, positionValue,
    List.map_replicate, List.sum_replicate]

private theorem singleton_kinds : (Finset.univ : Finset Unit).toList = [()] := by
  have h : (Finset.univ : Finset Unit) = {()} := by
    ext i
    cases i
    simp
  rw [h]
  simp

private theorem stock_test (winner : Player) (c : Unit → Fin 4) :
    let stock := copies Finset.univ.toList (fun i ↦ (c i).val)
    let wild := Finset.univ.filter (fun i ↦ (c i).val = 3)
    ∃ fuel, exampleGame.Passes (exampleGame.stockValue stock) wild winner fuel (-winner)
      (.active .negAnchor :: stock.map Slot.fresh) := by
  dsimp only
  have h := simulate_sound (c ()).val ((c ()).val == 3) winner 11 (-winner) _
    (eight_games (c ()) winner)
  have hw : Finset.univ.filter (fun i : Unit ↦ (c i).val = 3) =
      wildSet ((c ()).val == 3) := by
    ext i
    cases i
    by_cases hi : (c ()).val = 3 <;> simp [wildSet, hi]
  rw [singleton_kinds, hw]
  simpa [copies, stockValue_replicate, List.map_replicate, start] using
    Exists.intro 11 h

/-- The example with failed direct Right witnesses still translates by every multiple of up. -/
public theorem stock_translation_identity (m : ℕ) :
    gameFromOptions [2 • up + star + m • up] [star + m • up, up + m • up] =
      stockAnchor + m • up := by
  let B : Unit → ℕ+ := fun _ ↦ ⟨3, by decide⟩
  have lower := exampleGame.bounded_comparison .negAnchor B .left (stock_test .left) (fun _ ↦ m)
  have upper := exampleGame.bounded_comparison .negAnchor B .right (stock_test .right) (fun _ ↦ m)
  have hs : exampleGame.stockValue (copies Finset.univ.toList (fun _ : Unit ↦ m)) =
      m • up := by
    rw [singleton_kinds]
    simp [copies, stockValue_replicate]
  dsimp only at lower upper
  rw [hs] at lower upper
  apply le_antisymm
  · simpa [StockGame.ComparisonFor, StockGame.cutOf, exampleGame, positionValue, terminal,
      Cut.translate, Cut.value] using upper
  · simpa [StockGame.ComparisonFor, StockGame.cutOf, exampleGame, positionValue, terminal,
      Cut.translate, Cut.value] using lower

end Xxoxxo.Decorated
