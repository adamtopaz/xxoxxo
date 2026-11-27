/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Decorated.MarkedCounts
import Xxoxxo.Decorated.CoordinateComparison
import Xxoxxo.Decorated.FixedPeriod
import Book.Diagram
import Xxoxxo.Decorated.Caps
import Xxoxxo.Decorated.Fixed
import Xxoxxo.Decorated.MarkedLayout
import Xxoxxo.Decorated.Coordinates
import Xxoxxo.Decorated.Finite

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What the ends remember" =>
%%%
tag := "decorated-paths"
%%%

Put two identical stones at each end of $`q^t`, where $`q=\mathtt{xxo}`. If the right
cap is black, the board is worth $`\lceil t/2\rceil u` for either left cap. With a white
right cap the usual coefficient is $`\lfloor t/2\rfloor`. Two white caps give zero
through three blocks. At two blocks the difference is already visible. Choose a block
count below to read all four words. The shaded letters are the caps.

:::Book.cappedBoards
:::

{docstring Xxoxxo.Decorated.capped_repeat_value}

# Find a family closed under captures

A capture through a decoration can leave a second exceptional letter near the new end.
For general fixed words $`A,B`, take a width $`M\ge\max(1,|A|,|B|)`. Record the first
and last $`M` letters and the phase of the periodic middle. With a background of length
$`a` there are $`a2^{2M}` labels. Once enough copies intervene, $`Ap^tB` has a single
fixed label as $`t` varies. {name}`Xxoxxo.Decorated.exists_fixed_edges_repeat` gives
that label and {name}`Xxoxxo.Decorated.fixed_edges_card` counts the choices.

An interval in a board, trimmed by $`M` at both ends, lies inside the parent's periodic
middle. A capture recolors only the new endpoint. These observations prove closure for
all long followers, with shorter segments read literally. If a long fragment can grow
by $`d` cells in phase, the insertion can be made away from its ends and the capture.
With $`T\ge2M+2` and $`a\mid d`, the same two-fragment count gives $`B=2T+d`.
{name}`Xxoxxo.Decorated.decorated_split` identifies the children of a legal capture and
{name}`Xxoxxo.Decorated.fixedWidthWindow` packages the shifts for finite verification.

# Keep just the reachable caps

For two-stone caps we can check a smaller collection. The first kind is the familiar
twelve ordinary endpoint types. The second retains one intact cap, one far-end stone,
and interior phase zero or two. A right cap can be read from the other end. Reversing
`xxo` gives `oxx`, which accounts for phase two. The third kind retains both caps and
has length $`3t+4`. After a capture, neither fragment retains both full caps. In the formal proof {name}`Xxoxxo.Decorated.reachableCap_fragments` verifies
closure using literal words, and {name}`Xxoxxo.value_reverse` justifies reflection.

The initial shifts run from length $`34` through $`73`. At each length there are
$`12+8` ordinary or one-cap types. Four two-cap cases occur at each of the fourteen
lengths congruent to one modulo three. This gives $`800+56=856` shifts. Similarly the
six reference lengths have $`120+8=128` positions, each with a witness for each player.
The existing ordinary-endpoint checks supply their portion of these totals. Translation
by $`u` gives the next six references, exactly as in the original proof.

{name}`Xxoxxo.Decorated.capped_family_periodicity` now gives the shift at every length
at least $`28`. The four displayed formulas need just the $`96` base values with
$`0\le t\le23`. Increasing $`t` by two adds six stones and one $`u` in each row.
The exceptional white-cap boards were all included among the bases.

# A cutoff belongs to a family

Try the left cap `x` and the right cap `xox`. At each of $`t=10,12,14` the value after
adding two blocks _exceeds_ the old value plus $`u`. The shorter board in each pair
already has more than $`28` cells. To reuse a threshold, we must prove its finite
comparisons for the new family. The three strict tests have a single Lean statement.

{docstring Xxoxxo.Decorated.cap_cutoff_failure}

# Vary several blocks separately

In $`A_0p_1^{t_1}A_1\cdots p_d^{t_d}A_d`, identical colors can belong to different
blocks. Keep the marks when splitting a board. For one chosen block, a capture removes
at most one of its stones and distributes the surviving stones between at most two
intervals. A sufficiently long interval of that block can be resized in phase, away
from the capture and the interfaces with other blocks. The other coordinates then
retain their lengths. Fixed substrings, endpoint colors and boundary phases are finite
data even as the lengths vary.

In each coordinate below its threshold, keep its exact length. Above threshold, keep
the first representative of its residue class and count the steps removed.
{name}`Xxoxxo.Decorated.CoordinateWindow.compress` proves that the resulting vector is
in a finite box and that both labels and option sets translate by the sum of those
steps. Its conclusion produces precisely the stock needed by the
{ref "bounded-strategies"}[finite strategy test].

To see the move correspondence in Lean, start with
{name}`Xxoxxo.Decorated.Marked.Capture.erase_mem_fragments` and
{name}`Xxoxxo.Decorated.Marked.lift_capture`. They let us forget marks or recover
them on an actual move. The two splice lemmas move a whole period on the long
daughter while keeping the two captured cells together.
{name}`Xxoxxo.Decorated.Marked.BlockInsertion.intervalType_eq` checks the unchanged
finite profile. {name}`Xxoxxo.Decorated.Marked.layout_options_shift` then states
the two-way option correspondence for a literal layout of fixed words and variable
blocks. Its threshold is measured in cells of the chosen block, regardless of the
lengths of the other blocks.


Erasing the block labels recovers the literal concatenation of the chosen
decorations and powers of the motifs. A capture erases exactly one source.
Consequently the two daughters together have either the original count of
cells from a given block or one fewer, according to the label on that source.
{name}`Xxoxxo.Decorated.Marked.erase_layout_repetitions` and
{name}`Xxoxxo.Decorated.Marked.Capture.blockCounts_split` are the two statements
that transfer between the marked coordinates and the actual word.

To use the finite box in a comparison, give each type its own coordinate
window and verify the reference strategy at every point of the box. Induction
on actual moves then carries the chosen inequality to every count vector.
{name}`Xxoxxo.Decorated.CoordinateWindow.comparison_of_typed_box` assembles
this reduction. For a single repeated block with fixed decorations,
{name}`Xxoxxo.Decorated.fixed_repetitions_period` transfers the length shift
to an identity on whole repetitions.
