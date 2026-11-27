/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Path
public import Xxoxxo.Affine.Patterns
import Xxoxxo.Affine.Data.Xxxo.Instances
meta import Xxoxxo.Certificate.CaseTactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # One-sided finite affine Clobber checks -/

namespace Xxoxxo.Affine

/-- The proposal is below the true path value in the initial window. -/
public theorem xxxo_initial_checks (n : ℕ) (e : PathEnds xxxo) (hlo : 57 ≤ n) (hhi : n < 106) :
    pathProposal 49 8 (2 • up + star) (pathFamily xxxo n e) ≤ value (pathFamily xxxo n e) := by
  rcases e with ⟨s, l, r⟩
  interval_cases n <;> fin_cases s <;> cases l <;> cases r
  apply_finite_rows Xxoxxo.Affine.Data xxxo_initial 57 106 4 1

/-- The cut comparison and Left witness at each reference board. -/
public theorem xxxo_reference_checks (n : ℕ) (e : PathEnds xxxo) (hlo : 106 ≤ n) (hhi : n < 114) :
    let w := pathFamily xxxo n e
    pathProposal 49 8 (2 • up + star) w ≤ pathCut 49 8 (2 • up + star) w ∧
      ∃ l ∈ optionValues (pathProposal 49 8 (2 • up + star)) w .x,
        pathCut 49 8 (2 • up + star) w ≤ l + (2 • up + star) := by
  rcases e with ⟨s, l, r⟩
  interval_cases n <;> fin_cases s <;> cases l <;> cases r
  apply_finite_rows Xxoxxo.Affine.Data xxxo_reference 106 114 4 1

/-- The proposed whole-block inequality in its initial window. -/
public theorem xxxo_whole_checks (t : ℕ) (hlo : 1 ≤ t) (hhi : t ≤ 14) :
    xxxoBound t ≤ value (repeatWord xxxo t) := by
  interval_cases t
  apply_finite_rows Xxoxxo.Affine.Data xxxo_whole 1 15 0 1

end Xxoxxo.Affine
