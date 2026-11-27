/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Affine.Applications
import Xxoxxo.Affine.EvenRuns
import Xxoxxo.Robust.CycleGraph

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Reading a periodic board" =>
%%%
tag := "affine-values"
%%%

Changing one stone can change the whole game, even when the period has zero increment.
Write $`p=\mathtt{xxoo}`. Place a white stone on the left of $`p^t` and the game is
$`u`. Place a black stone on the right instead and it is $`-u`. Place both and it is
$`*`, a first-player win. All three answers hold from the very first block.

# How many positions determine a zero period?

For `xxoo`, $`T=6` and $`d=4`. There are four phases and four pairs of endpoint colors.
Ten new lengths, $`10` through $`19`, give $`160` identities. The zero game has a
presentation with empty option lists, so there are no extra increment moves to answer.
{name}`Xxoxxo.Affine.xxoo_endpoint_periodicity` extends the identities to all lengths.
The values with an extra stone at one or both ends follow by reducing to one or two
blocks. Their Lean names are {name}`Xxoxxo.Affine.xxoo_left_value`,
{name}`Xxoxxo.Affine.xxoo_right_value` and {name}`Xxoxxo.Affine.xxoo_both_value`.

For `xxxxoo` the period is six from $`T=43`. The six phases give $`24` types, and the
$`49` new lengths from $`49` through $`97` give $`1{,}176` identities.
Define $`J(g)=\{0\mid g\}`. Prefixing the repeated word by a single white stone gives
$`J(J(J(u+*)))` for every $`t\ge4`. The five directly checked values end at $`t=8`.
A step from eight blocks to nine already starts on a board of length $`49`, beyond the
threshold. The full statement is {name}`Xxoxxo.Affine.xxxxoo_left_value`.

# A reply that explains why even runs vanish

There is a second route to some of the zero values. A _run_ is a maximal block of stones
of one color. Suppose the interior runs have even length and a singleton end run, if
present, is black. After any opening capture by Black, the attacked white run still
has a stone next to the target. White captures back onto the same target. The two
vacancies isolate the last stone moved. On the source side the black run has shortened
by one and become an end run. On the other side a white run has lost two stones. An
outer white remainder is monochromatic and inert. A vanished white run exposes a black end.
Thus the same condition holds on every active
fragment. Induction on length puts their sum at most zero. Every Black opening has a
White reply to a game at most zero, which is precisely what Conway comparison requires.

Exchanging colors proves the reverse inequality for the color-reversed condition.
When both end runs have length at least two, both inequalities apply.
{name}`Xxoxxo.value_eq_zero_of_even_runs` gives the zero value. In particular, a string
of repeated blocks $`\mathtt{x}^{2a}\mathtt{o}^{2b}` has value zero,
by {name}`Xxoxxo.value_evenRunWord`.

# Close the path into a cycle

Number the stones of $`q^t`, $`q=\mathtt{xxo}`, cyclically. A capture leaves one vacancy
and hence one path. Read that path from the recolored target, continuing in the direction
of capture. Black always leaves $`\mathtt{x}\,q^{t-1}\mathtt{x}`. For $`t\ge2` White
always leaves $`\mathtt{oxo}\,q^{t-2}\mathtt{xx}`. For one block White leaves `ox`, worth
star. This orientation handles captures across the join and makes reflected moves give
the same word. {name}`Xxoxxo.Affine.mem_cyclePaths_repeat` identifies _all_ legal options.

Denote the two path values by $`l_t,r_t` and the cycle value by $`Z_t`. At $`t=10` the
paths have $`29` cells. Both therefore gain $`u` when two more blocks are added. Four
such steps translate the two options by $`4u=\{0\mid 3u+*\}`. It remains to check

$$` Z_h\le l_h+4u,\qquad r_h+4u\le Z_h+3u+* \qquad(10\le h\le17). `

Together with the directly checked values at one through seventeen blocks, these eight
pairs of inequalities cover every larger cycle. The two-block path is worth $`u`.
Closing it into a circle gives the exceptional zero in the following theorem.

{docstring Xxoxxo.Affine.xxo_cycle_value}

This calculation also describes the game on an actual cycle graph. After each
capture, choose the new target as the first vertex of a path and enumerate the
remaining occupied vertices around the circle, away from the vacancy. The map
preserves colors and adjacency, including at the join. Thus
{name}`Xxoxxo.Robust.value_cycle` identifies graph play with the cut of
oriented path options for every word of length at least three, and
{name}`Xxoxxo.Robust.xxo_graph_cycle_value` transfers the formula to that graph.

# A lower bound for `xxxo`

Here a positive drift and a star occur in the same step. Set $`D=2u+*=\{0\mid u\}`
and extend the actual values at lengths $`49` through $`56` by $`D` per eight cells.
There are $`784` comparisons $`C\le G` below the option threshold $`106`.
For the eight reference lengths $`106,\ldots,113` and sixteen endpoint types, check
$`C_h\le Q_h` and exhibit one Left option with $`Q_h\le l+D`. The inductive argument
now compares every proposed value with the true value.
{name}`Xxoxxo.Affine.xxxo_endpoint_lower` is this all-types result.

For a whole number of blocks, let $`a_t=t` for odd $`t` and $`a_t=t-1` for even $`t`.
Add a star to $`a_tu` precisely when $`t\bmod4` is one or two. This lower bound and
the proposal both increase by $`2u+*` in passing from $`t` to $`t+2`, since two stars
cancel. The checks at $`t=13,14` lie on seed lengths $`52,56`, so the induction compares
the explicit bound with the _proposal_ at all later lengths. Composing with the preceding
comparison gives the result for the true value.

{docstring Xxoxxo.Affine.xxxo_whole_lower}
