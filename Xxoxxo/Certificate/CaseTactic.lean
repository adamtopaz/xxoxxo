/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public meta import Lean.Elab.Tactic

/-! # Assemble theorems from closed finite cases -/

public meta section

open Lean Elab Tactic

/-- Apply the closed facts after numeric and endpoint case splits.
A phase count of zero selects facts indexed by the number alone. -/
elab "apply_finite_rows " scopeName:ident kind:ident lo:num hi:num phases:num
    stride:num : tactic => do
  let mut suffixes := []
  if phases.getNat == 0 then
    suffixes := [""]
  else
    for p in [:phases.getNat] do
      for l in ["x", "o"] do
        for r in ["x", "o"] do
          suffixes := s!"_{p}_{l}_{r}" :: suffixes
    suffixes := suffixes.reverse
  for n in [lo.getNat : hi.getNat] do
    if (n - lo.getNat) % stride.getNat == 0 then
      for suffix in suffixes do
        let name := Name.str scopeName.getId s!"{kind.getId}_{n}{suffix}"
        evalTactic (← `(tactic| next => exact $(mkIdent name)))

end
