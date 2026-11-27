/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.GraphPath
import Xxoxxo.Robust.MixedMotifs
import Xxoxxo.Robust.GraphEquiv
import Xxoxxo.Robust.Clipping

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What survives a change of board?" =>
%%%
tag := "robust-clobber"
%%%

Consider two ways to alter a long row of `xxo` blocks. Add six stones in phase, or
flip the color of one stone halfway along the row. The first operation eventually
adds exactly one up. The second can change the legal captures on both sides of
the flipped stone. To estimate its effect we need an inequality between game
values, one that continues to hold when either board is played alongside any
other game.

# Start from the occupied graph

View a position as a finite set of occupied vertices of a host graph together
with the color at each occupied vertex. A capture uses an edge between opposite
colors. It deletes the source and repaints the target. The vacated vertex will
never take part in play again. In particular, an edge crossing a vacancy in a
drawing of a row has no significance unless the host actually contains that edge.

The two directions on a bichromatic edge give one move to each player. This
remains true after every capture, so a position and all its followers are
_dicot_. The number of occupied vertices drops by one at each move. It supplies
both the induction that constructs the game and a bound on the length of play.

In Lean, {name}`Xxoxxo.Robust.Legal` records the source, target, colors and
adjacency. {name}`Xxoxxo.Robust.form` builds the game tree. Keeping the tree
allows later arguments to inspect followers and birthdays.
{name}`Xxoxxo.Robust.value` passes to the game value, where two different trees
can be equal. Relabeling the occupied vertices gives equal values by
{name}`Xxoxxo.Robust.value_congr`.

If the occupied vertices split into two parts with no edge between them, every
capture occurs entirely in one part. The same separation holds afterward.
Inducting on occupation identifies the two lists of options with the options
of a disjunctive sum. This justifies adding the values of components, even
when both components sit inside the same host graph. Applying it to the two sides
of a vacancy proves {name}`Xxoxxo.Robust.value_path`, which identifies the graph
and word evaluators on every occupied path.

{docstring Xxoxxo.Robust.value_eq_add_restrict}

# Why the error depends on a neighborhood

Compare a disjoint union of clean periodic paths with the graph obtained by
changing some stone colors and inserting edges. Mark each recolored vertex and
each inserted edge. For a motif of period at most $`p`, charge a vertex mark
for its radius-$`p+2` neighborhood. Charge an edge mark for the union of the
two endpoint neighborhoods. Count a vertex separately for each mark that charges
it. The resulting sum $`r` can decrease on a move even when no mark disappears.

Suppose each clean path, with arbitrary endpoints, differs from its length model
$`\lfloor n/d\rfloor D` by at most $`Mu` in either direction, and
$`-cu\le D\le cu`. Delete a stone and the lengths of the fragments sum to $`n-1`.
The difference between the parent quotient and the sum of the two fragment
quotients is zero or one. Three residual errors and at most one increment
bound the change under this surgery by $`(3M+c)u`. Freely chosen endpoints let
us repaint the target when it becomes a new end.

For a concrete scale, the `xxo` model has $`d=6`, $`D=u`, $`M=4` and $`c=1`.
The surgery bound is $`13u`. The graph comparison allows $`30u` per unit of
charge, and a radius-five ball on a path has at most eleven vertices. These
constants give $`330ku` in either direction for $`k` color changes, regardless
of the length of the path. {name}`Xxoxxo.Robust.residual_bounds` gives the clean
path estimate for every phase and both endpoint colors.

# What an exact comparison needs

An error bound compares whole graphs. An exact shift starts by comparing
_options_. Once the daughters of a capture are sufficiently long in total,
six cells can be inserted in one daughter away from the move. The translated
parents then have the same options as a translated cut. A separate game
argument determines the value of that cut. The {ref "affine-comparison"}[comparison
theorem] and the {ref "four-touches"}[four-touch proof] give two ways to do it.
