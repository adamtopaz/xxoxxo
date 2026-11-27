/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.GraphPath
public import Xxoxxo.Robust.Reward
public import Xxoxxo.Robust.Original

/-! # Rewarded Clobber

Heating the actual graph game pays exactly once per capture. The two base
values that appear in periodic formulas have explicit menu-dependent cuts.
-/

public noncomputable section

namespace Xxoxxo.Robust.Reward

open scoped IGame

variable {ι : Type} (B : ι → IGame.{0})

/-- The rewarded star offers a single choice of bonus and then ends board play. -/
def starForm : IGame.{0} := !{Set.range B | Set.range fun i ↦ -B i}

/-- The Right move in a rewarded up leaves a rewarded star together with the chosen debt. -/
def upForm : IGame.{0} := !{Set.range B | Set.range fun i ↦ starForm B + -B i}

theorem form_star : form B IGame.star = starForm B := by
  apply IGame.ext
  rintro (_ | _) <;> ext z <;>
    simp [mem_form_moves, starForm, signed, Set.mem_range, eq_comm]

theorem form_up : form B IGame.up = upForm B := by
  apply IGame.ext
  rintro (_ | _) <;> ext z <;>
    simp [mem_form_moves, upForm, signed, Set.mem_range, eq_comm, form_star]

@[simp] theorem hom_star : hom B star = Game.mk (starForm B) := by
  change hom B (Game.mk IGame.star) = _
  rw [hom_mk, form_star]

@[simp] theorem hom_up : hom B up = Game.mk (upForm B) := by
  change hom B (Game.mk IGame.up) = _
  rw [hom_mk, form_up]

/-- Play on an occupied graph with a menu of rewards for legal captures. -/
def graphValue {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : Position V) : Game.{0} :=
  Game.mk (form B (Robust.form G w))

theorem graphValue_eq_hom {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : Position V) :
    graphValue B G w = hom B (Robust.value G w) := (hom_mk B _).symm

/-- Each pair of blocks of the rewarded original row contributes one rewarded up. -/
theorem xxoxxo_rewarded (t : ℕ) :
    graphValue B (pathGraph (repeatXXO t).length) (pathPosition (repeatXXO t)) =
      ((t + 1) / 2) • Game.mk (upForm B) := by
  rw [graphValue_eq_hom, value_path, xxoxxo_conjecture_four_touch, map_nsmul, hom_up]

end Xxoxxo.Robust.Reward
end
