/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Background

/-! # The words and coefficient table for Clobber with two-stone caps -/

@[expose] public section

namespace Xxoxxo.Decorated

open Affine

/-- The background of the capped examples. -/
abbrev q : Word := [.x, .x, .o]

/-- A finite interval of the background starting at the specified phase. -/
def periodic (phase length : ℕ) : Word :=
  List.ofFn fun i : Fin length => backgroundLetter q (phase + i.val)

/-- A single surviving cap, with the two possible phases of its adjacent core. -/
def oneCapped (n : ℕ) (reflectedPhase : Bool) (cap far : Stone) : Word :=
  [cap, cap] ++ periodic (if reflectedPhase then 2 else 0) (n - 3) ++ [far]

/-- The two-capped type of a specified length. Whole blocks give lengths congruent to one. -/
def twoCapped (n : ℕ) (left right : Stone) : Word :=
  [left, left] ++ periodic 0 (n - 4) ++ [right, right]

/-- Two monochromatic caps surrounding the specified number of whole blocks. -/
def cappedRepeat (t : ℕ) (left right : Stone) : Word :=
  [left, left] ++ repeatXXO t ++ [right, right]

/-- The multiplier in the two-capped value table. -/
def cappedCoefficient (t : ℕ) (left right : Stone) : ℕ :=
  if right = .x then (t + 1) / 2
  else if left = .o ∧ t < 4 then 0
  else t / 2

@[simp] theorem periodic_length (phase length : ℕ) : (periodic phase length).length = length := by
  simp [periodic]

@[simp] theorem cappedRepeat_length (t : ℕ) (left right : Stone) :
    (cappedRepeat t left right).length = 3 * t + 4 := by
  simp [cappedRepeat]

/-- The distinct decoration for which some of the original-length shifts fail. -/
def asymmetricCapped (t : ℕ) : Word := [.x] ++ repeatXXO t ++ [.x, .o, .x]

end Xxoxxo.Decorated

end
