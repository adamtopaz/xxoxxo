/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Decorated.DirectShort
import Xxoxxo.Decorated.ShortArena
import Xxoxxo.Decorated.Induction
import Xxoxxo.Decorated.StockExample
import Xxoxxo.Decorated.Strict

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Winning with a bounded stock" =>
%%%
tag := "bounded-strategies"
%%%

A direct witness has a tight deadline. As soon as the opponent moves in an increment,
the witness answers in the board component. Sometimes a player can win by delaying that
answer. How could a finite test discover such a strategy when the number of increment
copies is unbounded?

# Play the comparison itself

Write $`Q(S)=\{L+S\mid R+S\}`. To prove $`A+S\le Q(S)`, give Left a win moving second in

$$` Q(S)-A-\sum_i m_i K_i,\qquad S=\sum_i m_iK_i. `

While the cut is untouched, track the current follower $`F` of $`-A` and each copy of
$`-K_i` that has already been played in. An unused copy of the same kind offers exactly
the same choices as any other unused copy. If either player settles the cut by choosing
$`q`, the new component is $`q+S`. Each untouched negative copy cancels its positive
partner, leaving the ordinary game

$$` q+F+\sum_{\text{used copies }(i,H)}(K_i+H). `

A used copy whose follower $`H` has become zero still counts as used. Its positive
partner remains in this formula. This explains the distinction between `active` and
`fresh` in {name}`Xxoxxo.Decorated.Slot`.

# What the cutoff means

Choose a positive cutoff $`B_i` for each kind. Test the exact stocks
$`0,1,\ldots,B_i-1` and one additional class representing _at least_ $`B_i` copies.
In the additional class, put exactly $`B_i` copies on the model board. If the last fresh
one is touched before the cut move, the designated player loses the test immediately.
This rule makes a successful strategy portable. Every live large stock still has a fresh
copy available to represent a move in any of the additional copies in the genuine game.

{name}`Xxoxxo.Decorated.StockGame.mem_actual_options` proves both directions of this
correspondence, including the payoff after settlement. In
{name}`Xxoxxo.Decorated.StockGame.passes_sound`, a winning choice on one's own turn and
a win against every opponent choice are exactly the two induction steps. Interchanging
the desired winner and the opening player proves the reverse comparison. The finite
test below bounds each game's depth by the sum of the ordinary component ranks plus one.
The argument `c` ranges over a finite product, with $`B_i+1` classes in coordinate $`i`.

{docstring Xxoxxo.Decorated.StockGame.comparison_of_finite_tests}

For ordinary short Conway game presentations, {name}`Xxoxxo.Decorated.short_game_comparison_of_finite_tests`
enumerates the actual moves and uses the number of proper subpositions as a decreasing rank.

The earlier method fits inside this one. Take $`A=Q(0)`. An opening in $`-A` can be
mirrored in the cut. After an opening to $`-a` in a copy of $`-K`, a Left witness $`l`
settles to $`l+K-A-a\ge0` with Right to play. At most one copy was used, so cutoff
two suffices. {name}`Xxoxxo.Decorated.StockGame.passes_of_direct_witness` formalizes
the two-ply strategy for either player.

# A test that needs the extra freedom

Use $`K=u` and $`A=\{2u+*\mid *,u\}`. A direct Right witness would require one of
$`r=*,u` to satisfy $`r+u\le A+*`. Both comparisons fail.
{name}`Xxoxxo.Decorated.stock_no_direct_right_witness` states that failure for the
chosen presentation of $`u`. Now try cutoff three. There are four stocks to test
($`0,1,2,\ge3`) and two desired winners. All eight games have a winning strategy.
Consequently,

$$` \{\,2u+*+mu\mid *+mu,\ u+mu\,\}=A+mu\qquad(m\ge0). `

{docstring Xxoxxo.Decorated.stock_translation_identity}

In the Lean proof, the ordinary arena contains seven positions. A residual game can be
adjudicated by locating an integer multiple of $`u` relative to one of four barriers
($`0,* ,A,A+*`). {name}`Xxoxxo.Decorated.barrier_comparisons` derives the thresholds
from adjacent game comparisons and monotonicity. A Boolean evaluator searches the
remaining finite moves. Its soundness proof supplies a formal winning strategy whenever
it returns true. [Read the evaluator and its proof](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Decorated/StockExample.lean)

# When the options shift and the value still falls short

Set $`J_n=\{nu\mid nu,\ nu+*\}`. Its two option sets shift by $`u` at every step. But
$`J_n+u` has two extra options, $`J_n` for Left and $`J_n+*` for Right.
Conway comparison shows $`J_n+*\le J_{n+1}`. This Right reply rules out
$`J_{n+1}\le J_n+u`. In the other direction, $`J_n` cannot be at least $`J_{n+1}`,
and the shared options pass the order test. Hence the inequality is strict every time.
{name}`Xxoxxo.Decorated.jCut_translate` gives the equality of option sets and
{name}`Xxoxxo.Decorated.jValue_add_up_lt_succ` gives the strict inequality of values.

For recursive board families, the stock game establishes the middle link
$`C_x\le A+S\le Q(S)\le Q_x`. The outer links can use ordinary cut domination.
Well-founded induction on smaller followers supplies $`Q_x\le G_x`.
{name}`Xxoxxo.Decorated.comparison_of_references` accepts independent reference data
for each direction of comparison.


To replay a bounded strategy, give the evaluator a Boolean test for the
ordinary comparison left after settling the cut. It checks any reply
available to the opponent and searches for one winning move on the
designated player's turn. A non-settling move decreases the sum of the
remaining follower ranks, so one more than this sum is sufficient depth.
{name}`Xxoxxo.Decorated.StockGame.checkPasses_iff` verifies the evaluator.
With exact stock sizes, {name}`Xxoxxo.Decorated.StockGame.passes_exact_stock_iff`
identifies the test with the true winning condition. Direct domination for
ordinary short presentations implies all cutoff-two tests by
{name}`Xxoxxo.Decorated.short_stock_direct_tests`.
