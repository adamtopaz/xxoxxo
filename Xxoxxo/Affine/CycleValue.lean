/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.CyclePeriod
import Xxoxxo.Affine.Finite.Exact

/-! # The value of the repeated xxo cycle -/

namespace Xxoxxo.Affine

/-- A cycle of two blocks is zero. Every other nonempty repeated cycle is worth one up
for each pair of blocks, rounding up. -/
public theorem xxo_cycle_value (t : ℕ) (ht : 1 ≤ t) :
    cycleValue (repeatXXO t) = if t = 2 then 0 else ((t + 1) / 2) • up :=
  cycle_value_of_checks four_up_presentation
    (fun n hlo hhi ↦ cycle_base_checks n hlo (by omega))
    (fun n hlo hhi ↦ cycle_witness_checks n hlo (by omega)) t ht

end Xxoxxo.Affine
