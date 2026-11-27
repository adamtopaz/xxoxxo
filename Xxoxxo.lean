/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Conjecture
public import Xxoxxo.Game.Reduction
public import Xxoxxo.Affine
public import Xxoxxo.Decorated
public import Xxoxxo.Robust
public import Xxoxxo.MainResults

/-!
# Finite certificates for partizan games and periodic Clobber

The public statements checked by Comparator are

* `Xxoxxo.MainResults.original_xxo`, the exact value of the original Clobber path.
* `Xxoxxo.MainResults.short_torsion_translation_stabilization`, stability of the two
  comparison flags of a translated cut under finite torsion.
* `Xxoxxo.MainResults.periodic_network_edit_bound`, the two-sided graph-edit estimate.

The original endpoint and repeated-block theorems are in `Xxoxxo`. The namespace
`Xxoxxo.Affine` contains cut comparison, splitting and window criteria. Bounded strategy
comparisons and Clobber with fixed decorations are in `Xxoxxo.Decorated`. Graph positions,
positive-exit stabilization and completions of the short-game group are in `Xxoxxo.Robust`.
-/
