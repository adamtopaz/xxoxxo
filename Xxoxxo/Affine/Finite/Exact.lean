/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Background
public import Xxoxxo.Affine.Patterns
public import Xxoxxo.Affine.CycleWords
import Xxoxxo.Affine.Data.Xxoo.Instances
import Xxoxxo.Affine.Data.Xxxxoo.Instances
import Xxoxxo.Affine.Data.Cycle.Instances
meta import Xxoxxo.Certificate.CaseTactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # Exact finite affine Clobber checks -/

namespace Xxoxxo.Affine

/-- The sixteen endpoint types of the period-four background in its verification window. -/
public theorem xxoo_zero_checks (n : ℕ) (e : PathEnds xxoo) (hlo : 10 ≤ n) (hhi : n < 20) :
    value (pathFamily xxoo n e) = value (pathFamily xxoo (n - 4) e) := by
  rcases e with ⟨s, l, r⟩
  interval_cases n <;> fin_cases s <;> cases l <;> cases r
  apply_finite_rows Xxoxxo.Affine.Data xxoo_zero 10 20 4 1

/-- The twenty-four endpoint types of the period-six background in its verification window. -/
public theorem xxxxoo_zero_checks (n : ℕ) (e : PathEnds xxxxoo) (hlo : 49 ≤ n) (hhi : n < 98) :
    value (pathFamily xxxxoo n e) = value (pathFamily xxxxoo (n - 6) e) := by
  rcases e with ⟨s, l, r⟩
  interval_cases n <;> fin_cases s <;> cases l <;> cases r
  apply_finite_rows Xxoxxo.Affine.Data xxxxoo_zero 49 98 6 1

public theorem xxoo_left_seed_checks (t : ℕ) (hlo : 1 ≤ t) (hhi : t ≤ 2) :
    value (.o :: repeatWord xxoo t) = up := by
  interval_cases t
  apply_finite_rows Xxoxxo.Affine.Data xxoo_left_seed 1 3 0 1

public theorem xxoo_right_seed_checks (t : ℕ) (hlo : 1 ≤ t) (hhi : t ≤ 2) :
    value (repeatWord xxoo t ++ [.x]) = -up := by
  interval_cases t
  apply_finite_rows Xxoxxo.Affine.Data xxoo_right_seed 1 3 0 1

public theorem xxoo_both_seed_checks (t : ℕ) (hlo : 1 ≤ t) (hhi : t ≤ 2) :
    value (.o :: (repeatWord xxoo t ++ [.x])) = star := by
  interval_cases t
  apply_finite_rows Xxoxxo.Affine.Data xxoo_both_seed 1 3 0 1

public theorem xxxxoo_left_seed_checks (t : ℕ) (hlo : 4 ≤ t) (hhi : t ≤ 8) :
    value (.o :: repeatWord xxxxoo t) = J (J (J (up + star))) := by
  interval_cases t
  apply_finite_rows Xxoxxo.Affine.Data xxxxoo_left_seed 4 9 0 1

/-- Four ups with one option on each side. -/
public theorem four_up_presentation : 4 • up = gameFromOptions [0] [3 • up + star] :=
  Data.four_up

public theorem cycle_base_checks (t : ℕ) (hlo : 1 ≤ t) (hhi : t ≤ 17) :
    cycleCutValue t = cycleTarget t := by
  interval_cases t
  apply_finite_rows Xxoxxo.Affine.Data cycle_base 1 18 0 1

public theorem cycle_witness_checks (t : ℕ) (hlo : 10 ≤ t) (hhi : t ≤ 17) :
    cycleCutValue t ≤ value (cycleLeftPath t) + 4 • up ∧
      value (cycleRightPath t) + 4 • up ≤ cycleCutValue t + (3 • up + star) := by
  interval_cases t
  apply_finite_rows Xxoxxo.Affine.Data cycle_witness 10 18 0 1

end Xxoxxo.Affine
