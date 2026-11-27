/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board
public import Xxoxxo.Decorated.CappedWords
import Xxoxxo.Decorated.Data.Instances
import Mathlib.Tactic.IntervalCases
meta import Xxoxxo.Certificate.CaseTactic

/-! # The bounded Clobber calculations for two-stone decorations -/

namespace Xxoxxo.Decorated

public theorem one_capped_shift_checks (n : ℕ) (phase : Bool) (cap far : Stone)
    (hlo : 34 ≤ n) (hhi : n < 74) :
    value (oneCapped n phase cap far) = value (oneCapped (n - 6) phase cap far) + up := by
  interval_cases n <;> cases phase <;> cases cap <;> cases far
  apply_finite_rows Xxoxxo.Decorated.Data shift1 34 74 2 1

public theorem one_capped_witness_checks (n : ℕ) (phase : Bool) (cap far : Stone)
    (hlo : 62 ≤ n) (hhi : n < 68) :
    let w := oneCapped n phase cap far
    (∃ l ∈ optionValues value w .x, value w ≤ l + 2 • up) ∧
      (∃ r ∈ optionValues value w .o, r + up ≤ value w + star) := by
  interval_cases n <;> cases phase <;> cases cap <;> cases far
  apply_finite_rows Xxoxxo.Decorated.Data witness1 62 68 2 1

public theorem two_capped_shift_checks (n : ℕ) (left right : Stone)
    (hlo : 34 ≤ n) (hhi : n < 74) (hmod : n % 3 = 1) :
    value (twoCapped n left right) = value (twoCapped (n - 6) left right) + up := by
  interval_cases n <;> try omega
  all_goals cases left <;> cases right
  apply_finite_rows Xxoxxo.Decorated.Data shift2 34 74 1 3

public theorem two_capped_witness_checks (n : ℕ) (left right : Stone)
    (hlo : 62 ≤ n) (hhi : n < 68) (hmod : n % 3 = 1) :
    let w := twoCapped n left right
    (∃ l ∈ optionValues value w .x, value w ≤ l + 2 • up) ∧
      (∃ r ∈ optionValues value w .o, r + up ≤ value w + star) := by
  interval_cases n <;> try omega
  all_goals cases left <;> cases right
  apply_finite_rows Xxoxxo.Decorated.Data witness2 64 68 1 3

public theorem capped_repeat_checks (t : ℕ) (left right : Stone) (ht : t < 24) :
    value (cappedRepeat t left right) = cappedCoefficient t left right • up := by
  interval_cases t <;> cases left <;> cases right
  apply_finite_rows Xxoxxo.Decorated.Data base 0 24 1 1

/-- Three strict increases for the asymmetric cap exceed the original affine shift. -/
public theorem cap_cutoff_failure (t : ℕ) (h : t = 10 ∨ t = 12 ∨ t = 14) :
    value (asymmetricCapped t) + up < value (asymmetricCapped (t + 2)) := by
  rcases h with rfl | rfl | rfl
  · exact Data.cutoff_10
  · exact Data.cutoff_12
  · exact Data.cutoff_14

end Xxoxxo.Decorated
