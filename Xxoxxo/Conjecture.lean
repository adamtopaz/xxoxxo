/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

import Xxoxxo.Certificate
public import Xxoxxo.Periodicity

/-!
# The value of concatenated copies of `xxo`
-/

public section

namespace Xxoxxo

/-- Every board in the endpoint family gains one `up` when its length increases by six. -/
theorem endpoint_periodicity (n : ℕ) (ends : Ends) (hn : 28 ≤ n) :
    value (family (n + 6) ends) = value (family n ends) + up :=
  endpoint_periodicity_of_finite_checks bounded_shift bounded_witnesses n ends hn

/-- Endpoint periodicity and the finite base checks give the value of every block repetition. -/
theorem repeats_of_endpoint_periodicity
    (periodicity : ∀ n ends, 28 ≤ n → value (family (n + 6) ends) = value (family n ends) + up)
    (t : ℕ) : value (repeatXXO t) = ((t + 1) / 2) • up := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t ≤ 24
    · exact bounded_main t ht
    have hlength : 3 * (t - 2) + 6 = 3 * t := by omega
    have hcount : (t + 1) / 2 = ((t - 2 + 1) / 2) + 1 := by omega
    have hstep : value (repeatXXO t) = value (repeatXXO (t - 2)) + up := by
      simpa only [← repeatXXO_eq_family (by omega : 0 < t - 2), hlength,
        ← repeatXXO_eq_family (by omega : 0 < t)] using
        periodicity (3 * (t - 2)) ⟨1, .x, .o⟩ (by omega)
    rw [hstep, ih (t - 2) (by omega), hcount, add_nsmul, one_nsmul]

/-- The linear Clobber position `(xxo)^t` is the disjunctive sum of `⌈t/2⌉` copies of up.
This is Conjecture 3.3 of Albert, Grossman, Nowakowski, and Wolfe. -/
theorem xxoxxo_conjecture (t : ℕ) : value (repeatXXO t) = ((t + 1) / 2) • up :=
  repeats_of_endpoint_periodicity endpoint_periodicity t

end Xxoxxo

end
