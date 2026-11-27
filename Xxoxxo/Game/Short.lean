/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.ShortArena
public import Mathlib.Algebra.Group.Subgroup.Order

/-! # Short values inside the Conway game group

A value is short when *some* presentation is short. This distinction matters for
operations on the quotient, where the chosen representative need not be finite.
-/

public noncomputable section

namespace Xxoxxo

/-- The subgroup consisting of values with a short presentation. -/
@[expose] def shortValues : AddSubgroup Game.{0} where
  carrier := Set.range Decorated.ShortForm.value
  zero_mem' := ⟨⟨0, inferInstance⟩, Game.mk_zero⟩
  add_mem' := by
    rintro _ _ ⟨⟨g, hg⟩, rfl⟩ ⟨⟨h, hh⟩, rfl⟩
    exact ⟨⟨g + h, @IGame.Short.add g h hg hh⟩, Game.mk_add g h⟩
  neg_mem' := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g.neg, g.value_neg⟩

/-- Short games modulo equality of Conway values. -/
abbrev ShortValue := ↥shortValues

/-- Pass from a short presentation to its value in the short-game group. -/
def Decorated.ShortForm.toShortValue (g : Decorated.ShortForm) : ShortValue :=
  ⟨g.value, ⟨g, rfl⟩⟩

end Xxoxxo
end
