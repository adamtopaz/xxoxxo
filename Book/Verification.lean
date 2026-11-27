/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/

import VersoManual
import Xxoxxo.Certificate
import Xxoxxo.Conjecture
import Xxoxxo.Game.Reduction

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Certificates for exact game values" =>
%%%
tag := "verification"
file := "Reading-the-Lean-proof"
%%%

A finite window is a mathematical reduction only if its entries are justified
for the game under discussion. In the original endpoint proof, for example, a
witness must name a move on a particular word and prove a comparison of its
value. An outcome table alone supplies neither item. The certificate separates
the calculation into a graph of previously justified game nodes, sum and order
proofs on those nodes, and identifications of the nodes with actual positions.

# Certificates for order and addition

A node consists of two lists of earlier nodes, interpreted as the Left and
Right options of a cut. Consider a proposed row asserting $`a\le b`. The row
must account for every Left option $`l` of $`a` by proving $`b\nleq l` and for
every Right option $`r` of $`b` by proving $`r\nleq a`. A row asserting
$`a\nleq b` requires just one such obstruction. These two kinds of row can refer
to one another at smaller positions. This sharing allows many boards to use
the same proof about a follower.

For example, a certificate can disprove an inequality by specifying an index
$`i` in the first game's Left list. The lookup certifies that the proposed
obstruction is indeed a legal option of the cut.

```lean
open Xxoxxo Xxoxxo.Certificate in
example (L R L' R' : List Game.{0}) (i : ℕ) (l : Game)
    (hl : L[i]? = some l) (h : gameFromOptions L' R' ≤ l) :
    ¬ gameFromOptions L R ≤ gameFromOptions L' R' :=
  compare_no_left L R L' R' i l hl h
```

To certify $`a+b=c`, enumerate the options obtained by moving in either
summand, construct the resulting cut, and compare it with $`c` in both
directions. The proposed node $`c` may be much shorter than the literal
form of the sum. A dominated Left option can be discarded in favor of a
larger option. A Left option with a Right reply no greater than the parent
can be bypassed by adding that reply's Left options. The Right rules are
dual. These operations explain how the search finds small forms. Mutual
comparison certifies the final equality regardless of how a candidate was
found. [Order and sum certificates](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Certificate/Kernel.lean) · [Domination and bypass lemmas](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Game/Reduction.lean)

# From nodes to path theorems

For a word $`w`, the board row must reproduce the lists of fragment pairs
computed from its legal captures. Each daughter already has a value row. The checker
combines the two values by a certified sum or by the zero identity. The resulting lists of
option values identify $`V(w)` with the proposed game node. For
$`w=\mathtt{xxo}`, this gives the Left option $`0+0` and the Right option
$`*+0`. The very same rule applies when the daughters have dozens of stones.

The two-up certificate contains $`18{,}909` game nodes, $`174{,}332`
comparison rows, $`12{,}818` sums and $`855` words. It supplies $`480`
six-cell shifts, $`72` pairs of legal witnesses and $`25` whole-block
values. The first shift equates lengths 34 and 28. It is already an
unconditional equality for every pair of endpoints and each of the three
phases.

```lean
open Xxoxxo in
example (e : Ends) :
    value (family 34 e) = value (family 28 e) + up :=
  bounded_shift 34 e (by decide) (by decide)
```

Here `bounded_shift` concerns the longer member of each pair, of length
$`34` through $`73`. The witnesses concern reference lengths $`62` through
$`67`. Neither finite statement assumes the period at larger lengths. The
{ref "induction"}[induction] combines the finite hypotheses in
{name}`Xxoxxo.endpoint_periodicity_of_finite_checks` to obtain every larger shift. Finally
{name}`Xxoxxo.repeats_of_endpoint_periodicity` combines the endpoint result
with the whole-block table. The {ref "four-touches"}[four-touch certificate]
has its own finite assumptions and data and uses no path longer than $`67`.
[Finite cases](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Certificate.lean) · [Endpoint and whole-block proofs](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Conjecture.lean)
