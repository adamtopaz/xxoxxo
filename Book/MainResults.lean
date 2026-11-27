/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.MainResults
import Xxoxxo.Conjecture
import Xxoxxo.Affine.Original
import Xxoxxo.Robust.TorsionSubgroup
import Xxoxxo.Robust.MixedMotifs
import Xxoxxo.Robust.Original

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The main theorems" =>
%%%
tag := "main-theorems"
%%%

All games here have normal play. An inequality is in Conway order. It
compares what Left can achieve in every disjunctive sum. Write $`u=\{0\mid *\}`
and $`*=\{0\mid0\}`. The three statements below use different measures of
length. The first counts whole blocks, the second counts copies of an
increment, and the third counts vertices near edits.

Each result also has a statement in a self-contained Comparator challenge.
The {ref "proof-guide"}[audit guide] explains the independent definitions and
how to check the three proofs together. [Read the challenge](https://github.com/adamtopaz/xxoxxo/blob/main/Challenge.lean)

# The original Clobber conjecture

For each nonnegative integer $`t`, the unbroken path consisting of $`t`
copies of `xxo` has value $`\lceil t/2\rceil u`. Here `x` is a black stone,
`o` is a white one, and a capture vacates its source. The equality includes $`t=0`. The stronger endpoint theorem allows both end colors to vary and
shows that six more cells add one up on every path of length at least $`28`
in the family.

{docstring Xxoxxo.MainResults.original_xxo}

{name}`Xxoxxo.Robust.xxoxxo_conjecture_four_touch` states the result for words.

{ref "four-touches"}[The four-touch proof] derives the endpoint theorem from
the general comparison mechanism and a certificate through length $`67`.
{name}`Xxoxxo.xxoxxo_conjecture` retains the original proof, and
{name}`Xxoxxo.Affine.xxoxxo_conjecture_via_affine` derives it via direct
option witnesses.

# Effective stabilization of translated cuts

Fix a short anchor $`A`, finite lists of short options $`L,R`, and a chosen
presentation of an increment $`D\ge0`. Suppose that all its options belong to
a finite subgroup $`T` of game values and that each member of $`T` has a short
presentation whose followers remain in $`T`. Define

$$`Q_n=\{L+nD\mid R+nD\},\qquad B_n=Q_n-nD.`

Both starting-player outcomes of $`B_n-A` become constant. A finite computation
gives a cutoff. If $`f` counts followers of $`-A`, including itself, and
$`q` counts distinct followers of all the listed cut options, the certified
cutoff is $`2|T|f(q+1)`. Accordingly each of $`A+nD\le Q_n`, $`Q_n\le A+nD`, and
equality can be tested for all $`n` by inspecting finitely many stocks.
The manuscript assumes $`D>0`. The proof only uses $`D\ge0` for monotonicity.
Without a sign assumption the same finite data give eventual periodicity.

{docstring Xxoxxo.MainResults.short_torsion_translation_stabilization}

The library version with the explicit bound is {name}`Xxoxxo.Robust.short_torsion_translation_stable_from_cutoff`.

In that declaration, `HasShortTorsionForms` is the follower hypothesis,
`shortCut` builds the cut from the two lists, and `leftFlag` records whether
Left wins for the starting player `p`. {ref "outcome-limits"}[The row calculation]
explains how to obtain the cutoff and what convergence means for game values.

# Stability for networks of periodic paths

Take a disjoint union of clean reference paths. Each motif $`i` has both
colors, period length at most $`p`, and a value model $`\lfloor n/d_i\rfloor D_i`,
with $`d_i\ge1`. Assume every phase and both end colors satisfy a two-sided
error bound of $`M_i u`, and $`-c_i u\le D_i\le c_i u`. Write $`H` for the
sum of the actual clean path values and $`E=\max_i(3M_i+c_i)`.

Recolor vertices and add edges. For $`L=p+2`, charge each changed vertex for
its radius-$`L` ball in the resulting occupied graph. Charge each added edge
for the union of the balls around its endpoints. Write $`r` for the sum of
these sizes. If $`G` is the value after editing, then

$$`H-Cr\,u\ \le\ G\ \le\ H+Cr\,u.`

The manuscript allows any $`C\ge\max(2E,E+3,6L)`. The formal proof establishes
the estimate already for $`C\ge\max(2E,E+3)` by charging every occupied vertex
in a marked monochromatic component directly to a nearby mark. A linearly
ordered numbering puts all the reference paths on a single ambient path
with some edges omitted. The actual graph may add edges between any vertices.

{docstring Xxoxxo.MainResults.periodic_network_edit_bound}

{name}`Xxoxxo.Robust.periodic_network_stability` is the library theorem.

Here `PathMotif` holds the residual and drift estimates, `InteriorColors` fixes
only vertices with two reference neighbors, and `Within` expands to the two
displayed inequalities. The {ref "robust-clobber"}[repair proof] explains how to
match captures and where the constants enter. Its `xxo` specialization permits
$`330k` ups of error for $`k` changed stones on a path, uniformly in path length.
