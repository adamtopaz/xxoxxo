/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board

/-!
# The two paths cut from an xxo cycle

Read each surviving path starting at the recolored target and proceeding away from the vacancy.
Both directions of a capture give the same word for that player's move.
-/

@[expose] public section

namespace Xxoxxo.Affine

/-- Path left by a black capture on a cycle of `t` repeated `xxo` blocks. -/
def cycleLeftPath (t : ℕ) : Word := family (3 * t - 1) ⟨0, .x, .x⟩

/-- Path left by a white capture on the same cycle. At one block this is `ox`. -/
def cycleRightPath (t : ℕ) : Word := family (3 * t - 1) ⟨1, .o, .x⟩

/-- Cut used in the reference comparisons after identifying all the cycle moves. -/
noncomputable def cycleCutValue (t : ℕ) : Game.{0} :=
  gameFromOptions [value (cycleLeftPath t)] [value (cycleRightPath t)]

/-- Proposed value of the cycle. Two blocks give the exceptional zero. -/
noncomputable def cycleTarget (t : ℕ) : Game.{0} :=
  if t = 2 then 0 else ((t + 1) / 2) • up

end Xxoxxo.Affine

end
