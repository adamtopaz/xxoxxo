/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Certificate
import Xxoxxo.Game.Reduction
import Xxoxxo.Conjecture

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Reading the Lean proof" =>
%%%
tag := "verification"
%%%

The statement below comes from the compiled library. The argument `t` counts blocks.
The multiplication symbol `•` denotes repeated addition in the group of games.

{docstring Xxoxxo.xxoxxo_conjecture}

{docstring Xxoxxo.endpoint_periodicity}

Here {name}`Xxoxxo.repeatXXO` concatenates a list of three stones $`t` times.
{name}`Xxoxxo.value` enumerates the moves of each player and gives every capture the sum of
its two fragment values. The codomain `Game` is the quotient of partizan games by mutual
comparison. Equality in the displayed statements thus has the usual combinatorial-game
meaning, even when two positions have different trees of legal plays.
The two proofs are collected in [the conjecture module](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Conjecture.lean).

# How the finite evidence reaches the kernel

Consider certifying `xxo`. Its sole Left move leaves two isolated `x` stones. The checker
must identify this as an actual legal cut of the word, attach the value zero to each
fragment, and add the two zeros. The analogous Right move yields a fragment worth
star and an empty fragment worth zero. The two option lists describe a game with the
value $`\{0\mid *\}`. The certificate does this same work on long words using references
to shorter words and previously constructed games.

* A _node_ is a pair of lists of earlier nodes, one per player. Two different nodes may
  describe equal games.
* To justify a _positive comparison_ $`A\le B`, a row supplies the smaller comparisons
  that rule out every Left option of $`A` and every Right option of $`B`.
  A _negative comparison_ needs just one option that violates the test.
* For a _sum_, the checker derives its option lists by moving in either summand.
  A shorter proposed form for the result must pass both directions of comparison.
* For a _board_, Lean checks the supplied fragment lists against its own executable
  capture rule. Each fragment's value and each sum already have proofs. Consequently
  the value proved here belongs to the word with the specified stones and endpoints.

This sharing matters. A single comparison can be cited in many later proofs. The
certificate for this argument uses 18,909 game nodes, 174,332 stored comparisons,
12,818 sums and 855 words. The final layer selects the 480 shift equalities, the
72 pairs of legal witnesses, and the 25 repeated-word values used in the induction.

The [generator](https://github.com/adamtopaz/xxoxxo/blob/main/scripts/generate_certificate.py)
proposes these rows. Lean turns them into ordinary declarations using the
[comparison and sum rules](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Certificate/Kernel.lean).
For instance, deleting a legal move from a proposed board changes the fragment list.
The equality with the enumerated list then fails at the stage where the board is certified.

# Following a proof in the source

The {ref "endpoints"}[argument about cuts] is
{name}`Xxoxxo.optionValues_family_shift`. The {ref "lifting"}[lifting lemma] is
{name}`Xxoxxo.gameFromOptions_translate_two_up`. They meet in
{name}`Xxoxxo.endpoint_periodicity_of_finite_checks`, which makes the finite assumptions
explicit. The unconditional theorem above applies it to
{name}`Xxoxxo.bounded_shift` and {name}`Xxoxxo.bounded_witnesses`.
The substitutions and bounds in the induction are in
[the periodicity module](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Periodicity.lean).

From a checkout with Elan installed, the following commands fetch the Mathlib cache,
check the proof, and report the transitive axioms used by the two main results.

```
lake exe cache get
lake build Xxoxxo
lake env lean scripts/Audit.lean
```


# Simplifying an option list

A Left option dominated by another Left option can be removed, since Left can
always choose the better move. Right has the reversed rule. A second
simplification concerns a Left option with a Right reply no greater than
the parent. Left can bypass that reversible option by including the reply's
Left options in the original list. The two order comparisons show the
replacement leaves the game value unchanged. Conjugation exchanges the two
players and gives the dual bypass. The lemmas
{name}`Xxoxxo.drop_dominated_left`, {name}`Xxoxxo.drop_dominated_right`,
{name}`Xxoxxo.bypass_reversible_left` and {name}`Xxoxxo.bypass_reversible_right`
state these rules for finite lists. In a certificate the test of mutual
comparison also works when the proposed simplification uses several rules
at once.
