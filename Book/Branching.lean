/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.ForkPeriod
import Xxoxxo.Robust.Bipartite

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Exact values away from the path" =>
%%%
tag := "branching-graphs"
%%%

Two quite different features of a graph can force an exact value. Many
indistinguishable leaves may eventually have the same effect as a single leaf.
On a complete bipartite graph, a conserved residue can decide between zero
and star without any periodic pattern in the coloring.

# How many black leaves can matter?

Attach $`k\ge1` black leaves to a black hub. Extend a path away from it with
colors $`(\mathtt{oxx})^t`. For every $`k` the value is $`\lceil t/2\rceil u`.
The first question is why changing the degree of the hub can leave its game
unchanged.

Fix a leaf color and let $`s` count pendant leaves of that color, $`b` those of
the opposite color, and $`d` the occupied external neighbors of the hub.
Set $`\epsilon=1` if the hub is opposite to the chosen color, and zero
otherwise. Compare two positions whose chosen-color leaf counts both exceed
or equal $`b+d+\epsilon`. Couple the two plays. A chosen-color leaf entering
the hub spends one such leaf but changes $`\epsilon` from one to zero.
An opposite leaf or external vertex entering the hub can increase $`\epsilon`,
but decreases $`b` or $`d`. An outward capture vacates the hub and isolates
all remaining leaves. The same move kinds are therefore available on both
boards until the counts cease to matter. Induction on total occupation gives
equality. This argument permits an arbitrary external graph.
{name}`Xxoxxo.Robust.pendant_saturation` implements the coupling.

In the fork, $`b=0`, $`d\le1` and $`\epsilon=0`. Every positive number of
black leaves therefore gives the same value. Keeping one leaf turns the board
into an ordinary path with two black stones at its left end.
{name}`Xxoxxo.Robust.fork_value_via_path` applies the path theorem directly.

Keeping two leaves gives a second proof and a stronger periodicity
statement. Allow both the hub and the far end to have either color. A capture
away from the hub leaves an ordinary path and a smaller fork. A leaf entering
the hub leaves a path with a two-letter cap. Vacating the hub leaves isolated
stones and a path. Entering the hub from the arm leaves a small star-shaped
component and one long path. In each case, a six-cell insertion in a long
daughter translates its value by one up. The checker supplies $`160` shifts
through length $`73`, $`48` witnesses and $`24` base values. The induction
extends the shift to all four endpoint types on forks with at least $`28`
vertices. This counts the hub and both leaves, so the arm has at least $`25`
cells. Restricting to whole blocks and applying leaf saturation gives

{docstring Xxoxxo.Robust.fork_value}

{name}`Xxoxxo.Robust.fork_graph_periodicity` is the four-type induction.
{name}`Xxoxxo.Robust.fork_shift_checks`, {name}`Xxoxxo.Robust.fork_witness_checks`
and {name}`Xxoxxo.Robust.fork_base_checks` expose its finite inputs.

# A conserved residue

Put weights $`+1,-1` on the two parts of a bipartite graph. Let $`d` be
black count minus white count and $`s` the same sum weighted by side. A
black capture removes a black stone at its source and replaces a white by
black at its target. Thus $`d` increases by one. The two signed changes in
$`s` reinforce each other, giving $`+3` or $`-3` according to the direction.
White reverses both signs. {name}`Xxoxxo.Robust.residue_capture` proves
conservation of $`s\bmod3` on every bipartite host graph.

Suppose now that the host is _complete_ bipartite and $`d=0`. In a terminal
position, stones all occupy one side or they all have the same color. In the
latter case $`|d|\le1` allows at most one stone. In either case, for $`|d|\le1`
the terminal signed count is $`s=\pm d`. This is exactly where completeness
enters the argument.

When $`s\equiv0`, a first move leaves $`d=\pm1` with residue still zero, so
the position cannot be terminal. Any reply brings the counts back into
balance. Induction gives value zero on that smaller board, hence a
second-player win on the original board.

At nonzero residue, a balanced board is playable. Either first move leaves
a terminal position or every reply reaches a smaller balanced board of
value star. In both cases the first mover can win. To identify the value,
play the board alongside one star. If the opening is in that star, win
moving first on the board. If the opening capture ends board play, take
the star. Otherwise reply on the board and leave a smaller star-valued
board alongside the star, a zero game. Both players win moving second in
the sum, so the board itself equals star.

{docstring Xxoxxo.Robust.balanced_bipartite_value}

For $`K_{n,n}` with one black side and one white side, $`s=2n`. The value is
zero precisely when $`3\mid n`. In Lean, {name}`Xxoxxo.Robust.terminal_sideDifference`
gives the terminal classification. {name}`Xxoxxo.Robust.opposite_bipartite_value`
counts the two monochromatic sides explicitly.
