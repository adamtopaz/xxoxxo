/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Affine.Applications
import Xxoxxo.Affine.EvenRuns
import Xxoxxo.Affine.Finite.Exact
import Xxoxxo.Affine.Finite.Lower
import Xxoxxo.Robust.CycleGraph

open Verso.Genre Manual InlineLean
open Xxoxxo Xxoxxo.Affine

#doc (Manual) "Exact periods, cycles, and a lower bound" =>
%%%
tag := "affine-values"
file := "Reading-a-periodic-board"
%%%

# Zero increments

*Theorem.* For every phase and pair of endpoint colors, the `xxoo` family
has period four from length $`6`, and the `xxxxoo` family has period six
from length $`43`. The certificate uses a zero increment, whose empty
option lists make both witness conditions vacuous.

:::table +header (align := left)
*
  * Background
  * Seed threshold $`T`
  * Period $`d`
  * New lengths checked
  * Endpoint types
  * Equalities
*
  * `xxoo`
  * 6
  * 4
  * 10 through 19
  * 16
  * 160
*
  * `xxxxoo`
  * 43
  * 6
  * 49 through 97
  * 24
  * 1,176
:::

*Proof.* In each case the option threshold is $`B=2T+d`, and the checked
new lengths run from $`T+d` through $`B+d-1`. At each length there are
four endpoint color pairs and one phase per letter of the background.
The certificates {name}`Xxoxxo.Affine.xxoo_zero_checks` and
{name}`Xxoxxo.Affine.xxxxoo_zero_checks` give the finite identities.
Applying the zero-increment window yields
{name}`Xxoxxo.Affine.xxoo_endpoint_periodicity` and
{name}`Xxoxxo.Affine.xxxxoo_endpoint_periodicity`.

Put $`p=\mathtt{xxoo}`. For $`t\ge1` the following boards have fixed values.
$$`\operatorname{val}(\mathtt{o}\,p^t)=u,\qquad
\operatorname{val}(p^t\mathtt{x})=-u,\qquad
\operatorname{val}(\mathtt{o}\,p^t\mathtt{x})=*.`
Increasing $`t` by one preserves the type of each board and adds four cells.
The checked seeds $`t=1,2` suffice because the length with two blocks is
already at least six. The three inductions are
{name}`Xxoxxo.Affine.xxoo_left_value`, {name}`Xxoxxo.Affine.xxoo_right_value`,
and {name}`Xxoxxo.Affine.xxoo_both_value`.

For $`p=\mathtt{xxxxoo}` and $`J(g)=\{0\mid g\}`, the exact value is
$$`\operatorname{val}(\mathtt{o}\,p^t)=J(J(J(u+*)))\qquad(t\ge4).`
The checks at $`4\le t\le8` supply the seeds. The first extension from
$`t=8` starts at length $`49`, so the period of six covers every subsequent
repetition. This is {name}`Xxoxxo.Affine.xxxxoo_left_value`.

# Even runs

*Proposition.* Suppose all interior runs of a word have even length and
each singleton end run is black. Then its value is at most zero. Exchanging
the colors gives the dual lower bound. In particular, if each end run has
length at least two, the value is zero under the even-interior hypothesis.

*Proof.* After a Left opening, White can recapture at the same target from
the attacked white run, which contained at least two stones. The two vacancies
separate the recapturing stone from every remaining fragment. On the source side,
the black run has lost one stone and any remainder is an end run. On the target
side the white run has lost two stones. An interior run thus has even remainder,
with a black end exposed if the remainder is empty. An outer white remainder
is monochromatic. Every active fragment satisfies the original condition and
has smaller length. Induction makes their sum at most zero, so each Left option
has a Right reply at most zero. Conway comparison gives the upper bound.
{name}`Xxoxxo.value_le_zero_of_even_white_runs` formalizes these replies.
The two-sided proposition is {name}`Xxoxxo.value_eq_zero_of_even_runs`.

For example, every repetition of $`\mathtt{x}^{2a}\mathtt{o}^{2b}`
has value zero for positive $`a,b`. Lean also covers zero block lengths,
which give monochromatic words. This is {name}`Xxoxxo.value_evenRunWord`.

# Cyclic repetitions

*Theorem.* Let $`Z_t` be graph Clobber on a cycle colored by
$`q^t`, where $`q=\mathtt{xxo}` and $`t\ge1`. Then
$$`Z_t=\begin{cases}0&t=2,\\ \lceil t/2\rceil u&t\ne2.\end{cases}`

*Proof.* For each legal capture, read the occupied path starting at the
target and following the direction of the capture around the circle.
Left always produces $`\mathtt{x}\,q^{t-1}\mathtt{x}`. Right produces
$`\mathtt{oxo}\,q^{t-2}\mathtt{xx}` for $`t\ge2`, and `ox`, worth
star, for $`t=1`. The orientation treats both directions and includes
edges across the join. The surviving graph is that path by the occupied
bijection in {name}`Xxoxxo.Robust.value_cycle`. The enumeration of the
two option sets is {name}`Xxoxxo.Affine.mem_cyclePaths_repeat`.

Denote the two path values by $`l_t,r_t`. From $`t=10` both paths have
length $`3t-1\ge29`. Increasing $`t` by two adds six cells with the
same phases and endpoints, so both option values increase by $`u`.
Thus $`t\mapsto t+8` translates the cut by $`4u=\{0\mid3u+*\}`.
The references are $`10\le h\le17` and the witnesses are
$$`Z_h\le l_h+4u,\qquad r_h+4u\le Z_h+3u+*.`
These witnesses identify the cut at $`t=h+8j` with $`Z_h+j(4u)`.
For $`t\ge18` the decomposition uses exactly one of the eight references,
and its coefficient increases by $`4j`. The initial values at
$`1\le t\le17` include the exception and supply all reference anchors.
The finite data are
{name}`Xxoxxo.Affine.cycle_base_checks` and
{name}`Xxoxxo.Affine.cycle_witness_checks`. The certificate for the
increment presentation is {name}`Xxoxxo.Affine.four_up_presentation`.
The graph formula is {name}`Xxoxxo.Robust.xxo_graph_cycle_value`.

The six-cell cycle is the exception even though the corresponding path
has value $`u`.

```lean
example : cycleValue (repeatXXO 2) = 0 := by
  simpa using xxo_cycle_value 2 (by decide)
```

# The lower bound for `xxxo`

Set $`T=49`, $`d=8`, and $`D=2u+*=\{0\mid u\}`. Extend the actual
seeds at lengths $`49,\ldots,56` by $`D` per step. The two-fragment
threshold is $`B=106`. For lengths $`57\le n\le105` the sixteen
endpoint types give $`784` initial comparisons $`C\le G`.
At each of the $`128` references $`106\le h\le113`, check
$`C_h\le Q_h` and find a Left option $`l` with $`Q_h\le l+D`.
The chosen increment has sole Left option zero, which accounts
for this witness inequality. These hypotheses give $`C\le G`
for all lengths and all endpoint types. The Lean statements are
{name}`Xxoxxo.Affine.xxxo_initial_checks`,
{name}`Xxoxxo.Affine.xxxo_reference_checks`, and
{name}`Xxoxxo.Affine.xxxo_endpoint_lower`.

*Corollary.* For $`t\ge1` put $`a_t=t` if $`t` is odd and
$`a_t=t-1` if $`t` is even. Put $`\epsilon_t=1` when
$`t\bmod4\in\{1,2\}` and zero otherwise. Then
$$`\operatorname{val}((\mathtt{xxxo})^t)\ge a_tu+\epsilon_t*.`

*Proof.* The first fourteen bounds are checked directly in
{name}`Xxoxxo.Affine.xxxo_whole_checks`. In particular, $`t=13,14`
give lengths $`52,56`, at which the proposal is the actual value.
Increasing the block count by two adds $`2u+*` to the proposal.
It adds two to $`a_t` and reverses the star parity, hence also adds
$`2u+*` to the explicit bound using $`*+*=0`. The two parity
inductions compare the bound with the proposal. Composition with
$`C\le G` gives {name}`Xxoxxo.Affine.xxxo_whole_lower`.
