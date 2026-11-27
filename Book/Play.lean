/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual

open Verso.Genre Manual

#doc (Manual) "A capture splits the game" =>
%%%
tag := "play"
%%%

Left moves black stones (`x`) and Right moves white stones (`o`). To move, pick up one of
your stones and replace an adjacent enemy stone with it. A player with no move loses.
Each capture removes one stone, so play on a finite path always ends.

# Read a position as a sum

Number the cells of `xxoxxo` from zero. Left can take the `x` in cell 3 and capture the
`o` in cell 2. The resulting row is `xxx·xo`, where the dot marks the vacated cell.
No stone can enter that cell, since a capture needs an enemy at its destination. Hence
no later move can cross it. A player may choose a move in `xxx` or in `xo`, which is
precisely the rule for the _disjunctive sum_ of these two games.

Write $`\{L\mid R\}` for a game with Left options $`L` and Right options $`R`.
A word of one color has no captures, so its value is the zero game
$`0=\{\;\mid\;\}`. On `xo` either player can capture and leave a single stone. Its value is
$`*=\{0\mid 0\}`, called _star_. Thus the particular move above leaves $`0+*=*`.

# Why the unit is up

On `xxo` both players have exactly one move. Left captures to the right, producing
`x·x`, worth $`0+0`. Right captures to the left, producing `xo·`, worth $`*`. Reading off
the two option values gives

$$`\operatorname{val}(\mathtt{xxo}) = \{0\mid *\} = u.`

Left wins $`u` whoever starts. But knowing only the winner would lose the distinction
between $`u` and $`2u`. The value of a game describes what it contributes when played
alongside any other game.

# Comparing options

In the game order $`G\le H`, Left does at least as well with $`H` as with $`G` in every
additive context. Conway's recursive test makes this order usable in a proof. To establish
$`G\le H`, rule out each of the following possibilities.

* Left can move in $`G` to $`g` with $`H\le g`.
* Right can move in $`H` to $`h` with $`h\le G`.

The comparisons on the options are smaller. This gives an exact finite computation on short
games. Mutual comparison gives equality of values, and adding the same game to both sides
preserves any comparison.

Applying the test to $`G\le G` shows that a Left option can never be at least $`G`, and a Right
option can never be at most $`G`. If Left has options $`a\le b`, retaining $`b` is enough.
For the shortened game $`G'`, the retained move prevents $`G'\le b`, and hence also
$`G'\le a`. The discarded option therefore contributes no obstruction to $`G\le G'`.
The shared options give the other comparison. Right can likewise discard a move when a
retained move has a smaller value. We will use this _domination_ rule when we
{ref "lifting"}[translate a board's options].
