/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Book.Diagram
import Xxoxxo.Certificate
import Xxoxxo.Decorated.Caps
import Xxoxxo.Decorated.CoordinateComparison
import Xxoxxo.Decorated.Finite
import Xxoxxo.Decorated.FixedPeriod
import Xxoxxo.Decorated.MarkedCounts

open Verso.Genre Manual InlineLean
open Xxoxxo Xxoxxo.Decorated

#doc (Manual) "Fixed decorations and independent blocks" =>
%%%
tag := "decorated-paths"
file := "What-the-ends-remember"
%%%

# A fixed-width family

Fix a nonempty periodic background $`p` of length $`a` and a width
$`M\ge1`. A board of length $`n\ge2M` has two prescribed lists of $`M`
end colors and a phase for its periodic interior. There are $`a2^{2M}`
labels. Shorter boards form a finite collection and can be represented by
the end lists alone. If $`M\ge\max(|A|,|B|)`, the boards $`Ap^tB`
have the same type for all sufficiently large $`t`. The first and last
$`M` letters have stabilized, and the interior starts in the same phase
relative to the start of $`p^t`. The checked count and uniform
representation are {name}`Xxoxxo.Decorated.fixed_edges_card` and
{name}`Xxoxxo.Decorated.exists_fixed_edges_repeat`.

An interval of the parent word has its own periodic interior after
trimming $`M` cells at each end. Those interior cells lie in the parent's
periodic interior. A capture can change only a newly exposed endpoint
of one of its fragments. This gives closure with arbitrary new end
colors, as formalized by {name}`Xxoxxo.Decorated.decorated_split`.

Suppose $`a\mid d` and $`T\ge2M+2`. A fragment of length at least $`T`
can be lengthened by $`d` inside its periodic interior, away from both its
end labels and the capture. The inverse applies from length $`T+d`.
The two-fragment count gives option translation from $`B=2T+d` when
the assigned values gain $`D` in each such step. With witness increment
$`K=kD`, check the new lengths $`T+d\le n<B+kd` and both witnesses on
$`B\le h<B+kd` for every type. The exact finite criterion is
{name}`Xxoxxo.Decorated.fixed_width_period_of_checks`.
If $`d=aj` for a positive integer $`j`, the length shift
adds $`j` whole blocks in every fixed word $`Ap^tB` at the required
lengths, by {name}`Xxoxxo.Decorated.fixed_repetitions_period`.

# Exact values with two-stone caps

*Theorem.* Let $`q=\mathtt{xxo}` and $`a,b\in\{\mathtt{xx},\mathtt{oo}\}`.
The coefficient of $`u` in $`\operatorname{val}(aq^t b)` is given by
the following table, for all $`t\ge0`.

:::table +header (align := left)
*
  * Left cap
  * Right cap `xx`
  * Right cap `oo`
*
  * `xx`
  * $`\lceil t/2\rceil`
  * $`\lfloor t/2\rfloor`
*
  * `oo`
  * $`\lceil t/2\rceil`
  * $`0` for $`t\le3`, then $`\lfloor t/2\rfloor`
:::

:::Book.cappedBoards
:::

*Proof.* The relevant types form a smaller family than all width-two
decorations. In addition to the twelve ordinary endpoint types, retain
one intact cap with a far-end stone, or retain both intact caps. The
core after a retained left cap starts at phase zero. A retained right
cap can be read by reversal, with the reverse period `oxx` at phase two.
This gives eight one-cap labels.
The four two-cap types occur at lengths $`n=3t+4`. A fragment that keeps
an intact cap retains its phase next to the cap, and a fragment that keeps
only one of its stones uses that stone as an ordinary endpoint. No
capture leaves both full caps in one fragment. The closure and reversal
facts are {name}`Xxoxxo.Decorated.reachableCap_fragments` and
{name}`Xxoxxo.value_reverse`.

Use $`(T,d,D,k)=(28,6,u,2)` with $`2u=\{0\mid u+*\}`.
At the forty new lengths $`34,\ldots,73` there are twenty ordinary
or one-cap types at every length. Four additional types occur at each
of the fourteen lengths congruent to one modulo three. The total is
$`40\cdot20+14\cdot4=856` shifts. At lengths $`62,\ldots,67` there are
$`6\cdot20+2\cdot4=128` boards and two witness comparisons per board.
The ordinary cases use the original certificate. The other cases are
{name}`Xxoxxo.Decorated.one_capped_shift_checks`,
{name}`Xxoxxo.Decorated.two_capped_shift_checks`,
{name}`Xxoxxo.Decorated.one_capped_witness_checks`, and
{name}`Xxoxxo.Decorated.two_capped_witness_checks`.

Translation by $`u` gives the witness comparisons for the next six
lengths. Compressing lengths modulo twelve above the reference window
proves the six-cell shift from $`28` for the capped family. The
$`96` checked values for $`0\le t\le23` start a two-block induction.
Each step adds one up, and the exceptional white-cap boards lie among
the initial values. This is {name}`Xxoxxo.Decorated.capped_family_periodicity`
followed by {name}`Xxoxxo.Decorated.capped_repeat_value`.

```lean
example : value (cappedRepeat 3 .o .o) = 0 := by
  simpa using oo_capped_oo 3

example : value (cappedRepeat 4 .o .o) = 2 • up := by
  simpa using oo_capped_oo 4
```

The threshold depends on the chosen family. For
$`G_t=\operatorname{val}(\mathtt{x}q^t\mathtt{xox})` there are three strict
inequalities $`G_{t+2}>G_t+u` at $`t=10,12,14`. The shorter lengths
are $`34,40,46`. The three kernel checks are stated together as
{name}`Xxoxxo.Decorated.cap_cutoff_failure`.

# Several repeated blocks

Consider $`A_0p_1^{t_1}A_1\cdots p_k^{t_k}A_k`. Mark each periodic
cell by its block and phase, and mark each fixed cell by its decoration
and location. After each capture the tags of either fragment trace an
interval of the original layout, and only an endpoint color can change.
The finite type records the retained fixed cells, the endpoint colors,
and the phases at the ends of each retained periodic portion.
{name}`Xxoxxo.Decorated.Marked.Capture.interval` proves the interval
invariant. Erasing the marks gives the literal word by
{name}`Xxoxxo.Decorated.Marked.erase_layout_repetitions`, and
{name}`Xxoxxo.Decorated.Marked.lift_capture` identifies the corresponding
ordinary moves.

For each marked block separately, the counts in the two fragments sum
to its original count less zero or one, according to the tag of the
source. This is {name}`Xxoxxo.Decorated.Marked.Capture.blockCounts_split`.
A long retained portion can be resized by a multiple of its period
without changing an interface, a recolored endpoint, or the capture.
If proposals gain $`D_i` upon such an insertion in coordinate $`i`,
the evaluated option sets gain $`D_i` upon that extension of the
parent. The theorem {name}`Xxoxxo.Decorated.Marked.layout_options_shift`
requires at least $`2T_i+d_i` cells of the selected block and permits
arbitrary lengths of the other blocks. More generally, with at most $`r` retained
portions and at most $`c` lost cells in one coordinate, both directions
work from $`rT+(r-1)d+c-r+1` when the corresponding local resizing
operations are available.

For type $`\tau`, let coordinate $`i` have threshold $`B_i`, step
length $`d_i`, and step game $`D_i`. For each long coordinate $`n_i`
take representative $`b_i=B_i+((n_i-B_i)\bmod d_i)` with stock
$`m_i=\lfloor(n_i-B_i)/d_i\rfloor`. A short coordinate retains its
exact length with stock zero. Thus the references lie in a finite
box, and the labels and option sets translate by
$`\sum_i m_iD_i`. This is {name}`Xxoxxo.Decorated.CoordinateWindow.compress`.
The middle comparison at every reference can be verified by a bounded
stock strategy. With the checked exceptions, well-founded induction
on captures gives the bound at every count vector, by
{name}`Xxoxxo.Decorated.CoordinateWindow.comparison_of_typed_box`.
