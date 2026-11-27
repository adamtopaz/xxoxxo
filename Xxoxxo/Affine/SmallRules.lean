/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Background
public import Xxoxxo.Affine.CycleWords
public import Xxoxxo.Affine.Patterns
public import Xxoxxo.Certificate.Kernel
import CombinatorialGames.Tactic.GameCmp

/-!
# Reading the finite certificates

These rules convert the finite game presentations used by the certificate into statements
about named games and literal boards. Each argument is a proof checked by the Lean kernel.
-/

public section

namespace Xxoxxo.Affine

open Xxoxxo.Certificate

theorem close_xxoo_left (t : ℕ) (a : Game.{0}) (h : value (.o :: repeatWord xxoo t) = a)
    (he : a = upNode) : value (.o :: repeatWord xxoo t) = up :=
  h.trans (he.trans upNode_eq)

theorem close_xxoo_right (t : ℕ) (a : Game.{0}) (h : value (repeatWord xxoo t ++ [.x]) = a)
    (he : a = gameFromOptions [starNode] [zeroNode]) : value (repeatWord xxoo t ++ [.x]) = -up := by
  have hneg : !{{IGame.star.{0}} | {0}} ≈ -IGame.up := by game_cmp
  rw [h, he, starNode_eq, zeroNode_eq]
  rw [up, ← Game.mk_neg]
  simpa [star, gameFromOptions] using Game.mk_eq hneg

theorem close_xxoo_both (t : ℕ) (a : Game.{0}) (h : value (.o :: (repeatWord xxoo t ++ [.x])) = a)
    (he : a = starNode) : value (.o :: (repeatWord xxoo t ++ [.x])) = star :=
  h.trans (he.trans starNode_eq)

theorem close_xxxxoo_left (t : ℕ) (a b : Game.{0}) (h : value (.o :: repeatWord xxxxoo t) = a)
    (hs : gameAdd upNode starNode = b)
    (he : a = gameFromOptions [zeroNode]
      [gameFromOptions [zeroNode] [gameFromOptions [zeroNode] [b]]]) :
    value (.o :: repeatWord xxxxoo t) = J (J (J (up + star))) := by
  rw [h, he, ← hs, gameAdd, zeroNode_eq, upNode_eq, starNode_eq, J, J, J]

theorem close_cycle_base (t : ℕ) (l r a : Game.{0}) (hl : value (cycleLeftPath t) = l)
    (hr : value (cycleRightPath t) = r) (h : gameFromOptions [l] [r] = a)
    (ht : cycleTarget t = a) : cycleCutValue t = cycleTarget t := by
  rw [cycleCutValue, hl, hr, h, ht]

theorem close_cycle_witness (t : ℕ) (l r g four three tail lsum rsum gsum : Game.{0})
    (hl : value (cycleLeftPath t) = l) (hr : value (cycleRightPath t) = r)
    (h : gameFromOptions [l] [r] = g) (hf : multiples 4 = four) (ht : multiples 3 = three)
    (hs : gameAdd three starNode = tail) (hls : gameAdd l four = lsum)
    (hrs : gameAdd r four = rsum) (hgs : gameAdd g tail = gsum)
    (hle : GameLE g lsum) (hre : GameLE rsum gsum) :
    cycleCutValue t ≤ value (cycleLeftPath t) + 4 • up ∧
      value (cycleRightPath t) + 4 • up ≤ cycleCutValue t + (3 • up + star) := by
  rw [cycleCutValue, hl, hr, h]
  change g ≤ gameAdd l (multiples 4) ∧
    gameAdd r (multiples 4) ≤ gameAdd g (gameAdd (multiples 3) star)
  rw [hf, ht, ← starNode_eq, hs, hls, hrs, hgs]
  exact ⟨hle, hre⟩

theorem close_four_up (a three tail : Game.{0}) (ha : multiples 4 = a)
    (ht : multiples 3 = three) (hs : gameAdd three starNode = tail)
    (he : a = gameFromOptions [zeroNode] [tail]) :
    4 • up = gameFromOptions [0] [3 • up + star] := by
  change multiples 4 = gameFromOptions [0] [gameAdd (multiples 3) star]
  rw [ha, ht, ← starNode_eq, hs, ← zeroNode_eq, he]

end Xxoxxo.Affine
end
