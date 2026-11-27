/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board
import Xxoxxo.Certificate.Instances
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Certified finite ranges

The proof-producing commands in `Certificate.Instances` establish individual theorems about
specific boards. Ordinary elimination on the length, phase and colors packages them here into
the three finite assertions used in the induction.
-/

namespace Xxoxxo

open Lean Elab Tactic in
/-- Fill the goals produced by finite case analysis, in length/phase/color order.
Each step elaborates an ordinary `exact` with the name of a certified case. -/
local elab "apply_certificate_rows " kind:ident lo:num hi:num : tactic => do
  let kind := kind.getId.toString
  let suffixes := if kind == "main" then [""] else Id.run do
    let mut result := []
    for phase in [:3] do
      for left in ["x", "o"] do
        for right in ["x", "o"] do
          result := s!"_{phase}_{left}_{right}" :: result
    return result.reverse
  for n in [lo.getNat : hi.getNat + 1] do
    for suffix in suffixes do
      let name := Name.str `Xxoxxo.Certificate s!"{kind}_{n}{suffix}"
      evalTactic (← `(tactic| next => exact $(mkIdent name)))

/-- The six-cell shifts at lengths 34 through 73, for each of the twelve endpoint types. -/
public theorem bounded_shift (n : ℕ) (ends : Ends) (hlo : 34 ≤ n) (hhi : n ≤ 73) :
    value (family n ends) = value (family (n - 6) ends) + up := by
  rcases ends with ⟨s, a, b⟩
  interval_cases n <;> fin_cases s <;> cases a <;> cases b
  apply_certificate_rows shift 34 73

/-- Both option witnesses for each board in the six reference lengths. -/
public theorem bounded_witnesses (n : ℕ) (ends : Ends) (hlo : 62 ≤ n) (hhi : n ≤ 67) :
    (∃ l ∈ optionValues value (family n ends) .x, value (family n ends) ≤ l + 2 • up) ∧
    (∃ r ∈ optionValues value (family n ends) .o, r + up ≤ value (family n ends) + star) := by
  rcases ends with ⟨s, a, b⟩
  interval_cases n <;> fin_cases s <;> cases a <;> cases b
  apply_certificate_rows witness 62 67

/-- The conjectured values on the first 25 repeated words, including the empty word. -/
public theorem bounded_main (t : ℕ) (ht : t ≤ 24) :
    value (repeatXXO t) = ((t + 1) / 2) • up := by
  interval_cases t
  apply_certificate_rows main 0 24

end Xxoxxo
