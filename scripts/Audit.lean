/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

import Xxoxxo

/-! # Axiom audit for the main results -/

/-- info: 'Xxoxxo.endpoint_periodicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Xxoxxo.endpoint_periodicity

/-- info: 'Xxoxxo.xxoxxo_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Xxoxxo.xxoxxo_conjecture
