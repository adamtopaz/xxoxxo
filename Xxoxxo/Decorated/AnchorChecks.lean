/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game
import Xxoxxo.Decorated.AnchorData.Instances

/-! # The stock example's certified game comparisons -/

namespace Xxoxxo.Decorated

/-- Eight comparisons for the unshifted anchor of the stock example. -/
public theorem stock_anchor_checks :
    let A := gameFromOptions [2 • up + star] [star, up]
    0 ≤ A ∧ ¬ A ≤ 0 ∧ A ≤ up ∧ ¬ up ≤ A ∧ A ≤ 3 • up + star ∧
      ¬ A ≤ 2 • up + star ∧ star ≤ A + up ∧ ¬ star ≤ A :=
  AnchorData.checked

end Xxoxxo.Decorated
