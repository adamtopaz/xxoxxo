/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game

/-! # Negation of finite game presentations -/

public section
namespace Xxoxxo
universe u

/-- Negate each option and exchange the Left and Right lists. -/
theorem neg_gameFromOptions (L R : List Game.{u}) :
    -gameFromOptions L R = gameFromOptions (R.map (- ·)) (L.map (- ·)) := by
  unfold gameFromOptions
  conv_lhs => rw [Game.ofSets_eq_mk, ← Game.mk_neg, IGame.neg_ofSets, Game.mk_ofSets]
  simp only [← Set.image_neg_eq_neg, Set.image_image, Game.mk_neg, Game.out_eq, optionSet_map]

/-- Exchanging the players fixes star. -/
theorem neg_star : -star = star := by
  rw [star, ← Game.mk_neg, IGame.neg_star]

/-- Two independent copies of star cancel. -/
theorem star_add_star : star + star = 0 := by
  conv_lhs => rhs; rw [← neg_star]
  exact add_neg_cancel _

end Xxoxxo
end
