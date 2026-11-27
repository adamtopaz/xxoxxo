/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Book.Diagram
import Book.Play
import Book.Endpoints
import Book.Lifting
import Book.Induction
import Book.Verification
import Book.Comparison
import Book.Windows
import Book.Consequences
import Book.Strategies
import Book.Decorations
import Book.Guide
import Book.Robustness
import Book.FourTouches
import Book.Rewards
import Book.Branching
import Book.Limits
import Book.MainResults
import Book.NonAffine

open Verso.Genre Manual
open Book

#doc (Manual) "Robust Clobber and periodic games" =>
%%%
shortTitle := "Robust Clobber and periodic games"
%%%

How much of a Clobber position's value survives when the row grows, the colors
change, or paths are joined into a graph? Three theorems give exact values,
finite comparison tests and uniform error bounds. Read their
{ref "main-theorems"}[statements, hypotheses and Lean declarations].

* *An exact value.* On a path of $`t` copies of `xxo`, with two black stones
  and one white in each block, the original conjecture is

  $$`\operatorname{val}\bigl((\mathtt{xxo})^t\bigr)=\lceil t/2\rceil\,u.`

* *A finite test.* Translate both option sets of a short game by $`nD`. For a
  positive increment with options in a finite subgroup with follower-closed presentations,
  both outcomes of $`\{L+nD\mid R+nD\}-nD-A` stabilize at a computable cutoff,
  for every short probe $`A`.
* *A bound for edited graphs.* Suppose clean periodic paths have bounded
  errors around their length models. Starting from their combined value $`H`,
  the value $`G` after recoloring vertices and adding edges satisfies
  $`H-Cr\,u\le G\le H+Cr\,u`. The error depends on neighborhoods of the edits.
  On an `xxo` path, $`k` arbitrary color changes cost at most $`330ku`.

Here $`u=\uparrow=\{0\mid *\}` is the game _up_. The first three rows illustrate
why values on a joined board need their own calculation.

:::firstBoards
:::

One block is worth $`u`. A second block leaves the value at $`u`, and a third brings it to
$`2u`. A vacancy between the first two blocks would give Left two independent copies of
$`u`. On the unbroken path, players can capture across the join.

Albert, Grossman, Nowakowski and Wolfe posed this as Conjecture 3.3 in
[_An Introduction to Clobber_](https://sites.ualberta.ca/~hayward/papers/AGNW.pdf).
Folkersen, Bashir, Tavakoli and Müller later checked the formula through $`28` blocks
in [_SEGClobber_](https://doi.org/10.1007/978-3-032-23657-9_2).

The proof begins where a stone leaves a vacancy. Each move cuts the row into two shorter
rows, and the cut may expose either color at either end. Allow all those endpoints. The
larger family satisfies a simpler law. Once a row has at least $`28` cells, adding six
cells in phase adds exactly $`u`. Establishing this law is the substance of the proof.

There are two questions behind this calculation. When do translated option sets
determine an exact shift of the game? And how much of the prediction survives if the
board has the wrong colors, or the joins between blocks cease to form a path?
{ref "robust-clobber"}[Graph Clobber] sets up the second question, including the
uniform bound for color changes on a long row. The {ref "four-touches"}[four-touch
argument] answers the first for the original conjecture by comparing two players'
choices in a finite stock.

The following chapters give the original endpoint proof, general finite comparison
theorems and applications to cycles, other motifs and fixed decorations.
Readers working directly in Lean can start with the {ref "proof-guide"}[worked
calculation and source map]. Each mathematical chapter also identifies the declarations
that implement its argument.

{include 1 Book.MainResults}

{include 1 Book.Robustness}

{include 1 Book.FourTouches}

{include 1 Book.Limits}

{include 1 Book.Branching}

{include 1 Book.NonAffine}

{include 1 Book.Play}

{include 1 Book.Endpoints}

{include 1 Book.Lifting}

{include 1 Book.Induction}

{include 1 Book.Verification}

{include 1 Book.Comparison}

{include 1 Book.Windows}

{include 1 Book.Consequences}

{include 1 Book.Strategies}

{include 1 Book.Decorations}

{include 1 Book.Rewards}

{include 1 Book.Guide}
