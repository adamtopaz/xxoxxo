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

open Verso.Genre Manual
open Book

#doc (Manual) "Robust Clobber and periodic games" =>
%%%
shortTitle := "Robust Clobber and periodic games"
%%%

Place two black stones and a white stone on a path. Repeat the pattern as many times as you like,
then play Clobber. What is the entire row worth?

Write `xxo` for one block and $`u=\uparrow` for the game _up_. With $`t` blocks the value is

$$`\operatorname{val}\bigl((\mathtt{xxo})^t\bigr)
     = \left\lfloor\frac{t+1}{2}\right\rfloor u.`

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

The first five chapters follow the original proof from the rules of play to the checked
Lean theorem. The {ref "affine-comparison"}[finite comparison theorem] explains which parts
survive when a board has a different background, when the players join its ends to make
a cycle, or when only one side of an inequality can be certified. The
{ref "bounded-strategies"}[stock game] gives a stronger test. The
{ref "decorated-paths"}[two-ended boards] illustrate how to retain fixed decorations during an induction.
To trace a particular calculation, follow {ref "proof-guide"}[the example with 31 blocks].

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

{include 1 Book.Guide}
