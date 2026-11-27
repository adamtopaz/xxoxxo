/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Affine.Comparison

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What a finite certificate must prove" =>
%%%
tag := "affine-comparison"
%%%

Suppose someone hands you a formula for the value of every board in an infinite family.
A game value describes how a position behaves even in the presence of other games.
Checking who wins on the first hundred boards would give very little information about
that formula. A certificate uses the _options_ on a finite set of boards. Those options
tell us which comparisons will continue to hold after any number of extensions.

# Two evaluations of the same move

Write $`G_x` for the actual game at a state $`x` and $`C_x` for its proposed value.
A legal move leaves a list of smaller states and may also leave a fixed game.
For instance, if a capture leaves two fragments $`y,z`, its option has value
$`G_y+G_z`. Evaluating the very same move at the proposed values gives $`C_y+C_z`.
Collect these latter values for Left and Right into a _cut_
$`Q_x=\{L_x\mid R_x\}`. Even at a reference board, $`C_x` and $`Q_x` have different
definitions. Their comparison is one of the finite tests.

In Lean, {name}`Xxoxxo.Affine.Move.eval` evaluates a single move with the supplied assignment.
{name}`Xxoxxo.Affine.MoveSystem.cut` evaluates all legal moves. The two occurrences of
`M.cut` in the theorem below use the same move system `M`.

# Compare an arbitrary board with a reference

Set aside finitely many exceptional states. Each remaining $`x` must have a reference
$`b` and a sum $`S` of allowed increments at $`b`. The requirement is

$$` C_x=C_b+S,\qquad L_x=L_b+S,\qquad R_x=R_b+S. `

The last two equalities concern membership. Two moves producing equal games may coincide
in the option set. The same reference can have several independent increments.
A list of copies records their multiplicities in {name}`Xxoxxo.Affine.ReferenceCover`.
There is no sign condition on the games in the list.

Here is the test for a lower bound. Check $`C_x\le G_x` on the exceptions and
$`C_b\le Q_b` on the references. Choose a presentation for each possible increment $`K`.
For _every_ Left option $`a` of $`K`, exhibit a Left option $`l` at the reference with

$$` Q_b+a\le l+K. `

To see why the test works, play in one particular copy of $`K` inside $`Q_b+S`.
The move to $`a` leaves $`Q_b+a+(S-K)`. The proposed witness remains available in the
board component and leaves $`l+S`. Adding $`S-K` to the displayed inequality proves that
Left does at least as well with the board move. For every Right move in the translated
cut, Right has the identical move in the sum. The comparison rule now gives
$`Q_b+S\le Q_x`. This is {name}`Xxoxxo.Affine.Cut.value_add_le_translate`.

# Induct on the actual rules of play

By induction each smaller proposed value is at most the actual value. Add these inequalities
within each move. The comparison rule for cuts gives $`Q_x\le G_x`. Together the steps read

$$` C_x=C_b+S\ \le\ Q_b+S\ \le\ Q_x\ \le\ G_x. `

The chain appears in this order in the proof of the following declaration. Its `actual`
argument identifies the game's usual recursive equation. Its `cover` argument supplies the
reference, copies and option-set equalities.

{docstring Xxoxxo.Affine.lower}

For an upper bound, choose a Right witness $`r` for each Right option $`a` of $`K`, with
$`r+K\le Q_b+a`. The comparisons at the exceptions and references reverse, as does the
final induction. {name}`Xxoxxo.Affine.upper` can be applied with its own proposal and references.
For a common proposal, the two inequalities yield equality by antisymmetry.
{name}`Xxoxxo.Affine.exact_value` packages that argument.
