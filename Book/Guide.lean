/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/

import VersoManual
import Xxoxxo.Affine.Applications
import Xxoxxo.MainResults
import Xxoxxo.Robust.Original

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A worked comparison and an independent specification" =>
%%%
tag := "proof-guide"
file := "Following-a-result-into-Lean"
%%%

# A one-sided certificate at 124 cells

The lower bound for $`(\mathtt{xxxo})^{31}` illustrates the distinction between
the reference length used to define a proposed value and the length used to
prove that it is a lower bound. The seed interval contains $`52` cells, or
thirteen whole blocks. The certified estimate there is at least $`13u+*`.
Going from thirteen to thirty-one blocks adds nine eight-cell increments
of $`2u+*` to the proposal. Since $`*+*=0`, the ten star summands cancel in pairs and the
proposal at $`124` cells is at least $`31u`.

For comparison with the actual game, compress $`124` into the _comparison_
window $`106,\ldots,113`. The reference is $`108`, with two eight-cell
steps remaining. Its certificate enumerates every legal capture and
evaluates the daughters under the proposal. On this word, the first Left
option is a capture from zero-based cell 2 to cell 3. Its two daughter
lengths are 2 and 105, and the certificate selects this move as the witness.
Two checks at $`108` enter the proof. The first compares the unshifted
proposal with that cut, $`C(108)\le Q(108)`. The second supplies a legal
Left option $`l` with $`Q(108)\le l+D` for $`D=2u+*`, which allows
the lower comparison to survive translation. Thus
$`C(124)=C(108)+2D\le Q(108)+2D\le Q(124)`.
Induction on daughter length then gives $`C(124)\le V((\mathtt{xxxo})^{31})`.
The seed arithmetic and the reference witness establish different inequalities
in the chain $`31u\le C(124)\le V((\mathtt{xxxo})^{31})`.

```lean
open Xxoxxo Xxoxxo.Affine in
example : 31 • up ≤ value (repeatWord xxxo 31) := by
  simpa [xxxoBound] using xxxo_whole_lower 31 (by decide)
```

The middle term is eliminated in {name}`Xxoxxo.Affine.xxxo_whole_lower`.
The endpoint comparison it uses is {name}`Xxoxxo.Affine.xxxo_endpoint_lower`.
These two declarations distinguish the numerical specialization of a theorem
from the proof that the comparison survives every legal move.
[Application proofs](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Applications.lean) · [Finite lower-bound data](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Finite/Lower.lean)

# An independent specification of the three results

A kernel-checked proof still leaves the question of what its statement means.
The standalone challenge defines graph play from upstream game and graph
theory. On an occupied set, a move chooses adjacent stones of opposite
colors, erases the source, and repaints the target. Recursion terminates on
the number of occupied vertices. For Theorem A, all $`3t` path vertices are
occupied, and precisely the indices $`i\equiv2\pmod3` are white. The following
is the public proof written with the independent target unfolded.

```lean
open Xxoxxo.MainStatements in
example (t : ℕ) :
    pathValue (n := 3 * t)
        (fun i ↦ decide (i.val % 3 ≠ 2)) =
      ((t + 1) / 2) • up :=
  Xxoxxo.MainResults.original_xxo t
```

Theorem B's target defines each winning flag in terms of comparison with zero
and counts the finite sets entering its cutoff. Theorem C's target defines
the clean path model for every endpoint choice and takes balls in the edited
occupied graph. The solution proves bridges from these definitions to the
ones used in the main proofs. In the original case this involves identifying
the game trees under the conversion of Boolean colors to stones, and then
identifying the resulting path word with `repeatXXO t`. This bridge invokes
{name}`Xxoxxo.xxoxxo_conjecture`, the proof using the original certificate
through length 73. The library also checks {name}`Xxoxxo.Robust.xxoxxo_conjecture_four_touch`
with its separate certificate through length 67.

Comparator builds the challenge and solution separately. For each requested
theorem it checks agreement of the types and their referenced definitions,
audits the transitive axioms of the solution, and replays its proof in Lean's
kernel. The configured axioms are propositional extensionality, classical
choice, and quotient soundness. The three holes at the end of the challenge
are the targets of this comparison. [Challenge](https://github.com/adamtopaz/xxoxxo/blob/main/Challenge.lean) · [Proof bridges](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/MainResults.lean) · [Comparator configuration](https://github.com/adamtopaz/xxoxxo/blob/main/comparator.json)

# Reproducibility

From a checkout with the pinned Lean toolchain, the following commands
regenerate the finite certificates in a fresh directory, check the library
and its exposition, audit the public results, and verify the three
independent statements. The last command uses Bubblewrap on Linux.

```
python3 scripts/check_certificate_reproduction.py
lake build Xxoxxo Book
lake env lean scripts/Audit.lean
lake comparator
```

The certificate generators use the Python standard library. The generated
declarations identify proposed board moves with the legal captures in Lean.
The bounded-stock search has a separate soundness theorem relating a
successful Boolean test to a winning strategy. These dependencies yield
independent places to audit the game rules, the finite data, and the
induction extending the data to arbitrary boards.
[Build and render instructions](https://github.com/adamtopaz/xxoxxo#reproduce-the-proof-and-book)
