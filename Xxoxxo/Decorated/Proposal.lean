/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Paths

/-! # Affine proposals for periodic paths with fixed decorations -/

@[expose] public section

namespace Xxoxxo.Decorated

variable {background : Word} {L R : ℕ}

/-- Keep a suffix of the specified width when selecting the reference word. -/
noncomputable def decoratedProposal (width T d : ℕ) (D : Game.{0}) (w : Word) : Game.{0} :=
  if w.length < T + d then value w
  else
    let seedLen := T + (w.length - T) % d
    value (w.take (seedLen - width) ++ w.drop (w.length - width)) + ((w.length - T) / d) • D

/-- The proposal is the true value throughout the seed window. -/
theorem decoratedProposal_short {width T d : ℕ} {D : Game.{0}} {w : Word}
    (h : w.length < T + d) : decoratedProposal width T d D w = value w := by
  simp [decoratedProposal, h]

/-- The reference word in the proposal preserves the decorations and phase. -/
theorem decoratedProposal_formula {width T d n : ℕ} (e : Edges background L R)
    (hL : L + width ≤ T) (hR : R ≤ width) (hperiod : background.length ∣ d) (hn : T ≤ n)
    (D : Game.{0}) :
    decoratedProposal width T d D (decoratedPath n e) =
      value (decoratedPath (T + (n - T) % d) e) + ((n - T) / d) • D := by
  by_cases hs : n < T + d
  · have hlt : n - T < d := by omega
    rw [decoratedProposal_short (by simpa using hs), Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    simp [show T + (n - T) = n by omega]
  · have hle := Nat.mod_le (n - T) d
    have hsum := Nat.mod_add_div (n - T) d
    have hdiff : n - (T + (n - T) % d) = d * ((n - T) / d) := by omega
    have hm : background.length ∣ n - (T + (n - T) % d) := by
      rw [hdiff]
      exact Nat.dvd_trans hperiod (Nat.dvd_mul_right _ _)
    unfold decoratedProposal
    rw [decoratedPath_length, ite_eq_right hs]
    dsimp only
    rw [decorated_trim e (by omega) hR (by omega) hm]

/-- Inserting a whole number of background periods adds the proposed increment. -/
theorem decoratedProposal_step {width T d n : ℕ} (e : Edges background L R)
    (hL : L + width ≤ T) (hR : R ≤ width) (hd : 0 < d)
    (hperiod : background.length ∣ d) (hn : T ≤ n) (D : Game.{0}) :
    decoratedProposal width T d D (decoratedPath (n + d) e) =
      decoratedProposal width T d D (decoratedPath n e) + D := by
  rw [decoratedProposal_formula e hL hR hperiod (by omega),
    decoratedProposal_formula e hL hR hperiod hn]
  rw [show n + d - T = (n - T) + d by omega]
  simp [Nat.add_div_right _ hd, add_nsmul, one_nsmul, add_assoc]

end Xxoxxo.Decorated

end
