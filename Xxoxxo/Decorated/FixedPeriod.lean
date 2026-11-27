/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Fixed

/-! # Transferring a fixed-width certificate to any fixed end decorations -/

public section

namespace Xxoxxo.Decorated

open Affine

/-- Exact finite-window tests give periodicity for every fixed-width type.
The hypotheses state only the bounded value and reference witness tests. -/
theorem fixed_width_period_of_checks {background : Word} {width T d : ℕ}
    (hwidth : 0 < width) (hT : 2 * width + 2 ≤ T) (hd : 0 < d)
    (hperiod : background.length ∣ d) (D : Game.{0})
    (K : Cut) (k : ℕ) (hk : 0 < k) (hK : K.value = k • D)
    (checked : ∀ n (e : Edges background width width), n < 2 * T + d + d * k →
      decoratedProposal width T d D (decoratedPath n e) = value (decoratedPath n e))
    (witnesses : ∀ n (e : Edges background width width), 2 * T + d ≤ n →
      n < 2 * T + d + d * k →
      let Q := WordFamily.moveCut (decoratedProposal width T d D) (decoratedPath n e)
      Q.LowerWitness K ∧ Q.UpperWitness K)
    (n : ℕ) (e : Edges background width width) (hn : T ≤ n) :
    value (decoratedPath (n + d) e) = value (decoratedPath n e) + D := by
  let F := fixedWidthFamily background hwidth
  let W := fixedWidthWindow background hwidth hT hd hperiod D
  have exact_value (m : ℕ) :
      decoratedProposal width T d D (decoratedPath m e) = value (decoratedPath m e) := by
    apply W.exact_value F.system_actual F.system_smaller K k hk hK checked ?_ (m, e)
    intro i e hi hj
    rw [WordFamily.system_cut]
    exact witnesses i e hi hj
  rw [← exact_value n, ← exact_value (n + d)]
  exact decoratedProposal_step e (by omega : width + width ≤ T) le_rfl hd hperiod hn D

/-- One certified fixed-width period applies to all concrete fixed decorations
of those widths once the repeated core has reached the certificate's threshold. -/
theorem fixed_repetitions_period {background : Word} (A B : Word) {width T period : ℕ}
    (hp : 0 < background.length) (hA : A.length ≤ width) (hB : B.length ≤ width)
    (D : Game.{0})
    (step : ∀ n (e : Edges background width width), T ≤ n →
      value (decoratedPath (n + background.length * period) e) = value (decoratedPath n e) + D)
    (t : ℕ) (ht : width ≤ t) (hlen : T ≤ A.length + background.length * t + B.length) :
    value (A ++ repeatWord background (t + period) ++ B) =
      value (A ++ repeatWord background t ++ B) + D := by
  obtain ⟨e, he⟩ := exists_fixed_edges_repeat background A B hp hA hB
  rw [he _ (ht.trans (Nat.le_add_right ..)), he _ ht, Nat.mul_add]
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step _ e hlen

end Xxoxxo.Decorated

end
