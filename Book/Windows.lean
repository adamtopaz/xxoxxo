/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Affine.Splitting
import Xxoxxo.Affine.PathTest
import Xxoxxo.Affine.Original
import Xxoxxo.Affine.Octal

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Finding a finite window" =>
%%%
tag := "affine-windows"
%%%

A reference is useful only if every sufficiently large board can reach one. In a splitting
game, a counting argument often supplies that reduction. The part that depends on the
rules of play is whether a long fragment can actually be resized.

# A long fragment in both directions

Suppose a move removes between one and $`c` cells and leaves at most $`r` fragments.
Give unused slots length zero. Suppose we can lengthen one fragment by $`d` once it has
length $`T`, preserving the move's legality, player, fragment types and other summands.
Suppose also that the operation can be undone on any fragment of length at least $`T+d`.
A proposed value that gains $`D` on that fragment gains $`D` on the entire move.

The reverse direction sets the threshold. On the board of length $`n+d`, if every
remaining fragment had length at most $`T+d-1`, the survivors would have total length
at most $`r(T+d-1)`. We can rule this out as soon as

$$` n+d-c>r(T+d-1),\qquad
    n\ge rT+(r-1)d+c-r+1. `

At this length the shorter board also has a fragment that can grow.
Thus every option on either board has a partner on the other. Lean's
{name}`Xxoxxo.Affine.split_options_shift` states the result as an equivalence for membership
of an arbitrary option value. Its `grow` and `shrink` hypotheses describe the two operations
on actual moves.

For a finite octal game the two slots are heaps and $`D=0`. The number of code
digits bounds the removal size $`c` and equals its maximum when the final digit is nonzero. Adding impartial games corresponds to nim-sum of their Grundy values.
The theorem {name}`Xxoxxo.Affine.Octal.guy_smith_of_classical_window` states the classical
test for a literal octal code. {name}`Xxoxxo.Affine.Octal.guy_smith` sharpens its window by
one heap size using the counting inequality above. [Siegel, Theorem 2.4](https://library.slmath.org/books/Book70/files/1006.pdf)

# Keep the endpoints when shortening a path

Fix a nonempty word $`p` and a step $`d` divisible by its length. A path type records two
endpoint colors and the phase of the _first interior cell_. A capture from cell $`i`
splits a length-$`n` path into lengths $`i` and $`n-1-i`. To grow the left fragment, move
the source to $`i+d`. To grow the right fragment, keep the source at $`i`. In both cases
the direction of capture stays the same. Divisibility preserves the interior colors.
The shorter resized fragment has at least two stones, so its endpoint and the stone
next to the source retain their roles. {name}`Xxoxxo.Affine.pathOptions_family_shift` proves
the resulting option correspondence.

Here $`r=2` and $`c=1`, so the option sets begin to translate at $`B=2T+d`.
The proposed _values_ begin their shift earlier, at $`T`. For $`n\ge T`, put
$`h=T+((n-T)\bmod d)`. Keep the first $`h-1` stones and the original last stone to
obtain the seed word. Then set

$$` C(n)=G(h)+\left\lfloor (n-T)/d\right\rfloor D. `

For $`n<T` take the actual value. Keeping the last stone ensures that the seed has
the same type even when its right endpoint disagrees with the periodic background.
This is the literal word operation in {name}`Xxoxxo.Affine.seedWord`.
{name}`Xxoxxo.Affine.pathProposal_step` proves its shift for each endpoint type.

# Choose a convenient increment presentation

It can be cheaper to check witnesses for $`K=kD` than for $`D` itself. The reference
lengths then run from $`B` through $`B+kd-1`. Each larger length has the form $`h+jkd`
for exactly one such $`h`. The option geometry supplies $`j` copies of $`K` in the
{ref "affine-comparison"}[comparison theorem].

For exact values, check consecutive value shifts through $`B+kd-1` and both witnesses at
the references. The shift checks identify the proposal with the actual value on all
shorter fragments, hence also identify the proposed cut with the actual cut at each
reference. {name}`Xxoxxo.Affine.path_period_of_checks` concludes the period of the actual game.
For a lower bound, checking $`C\le G` below $`B` and $`C_h\le Q_h` plus the Left witnesses
at the references suffices. This is {name}`Xxoxxo.Affine.path_lower_of_checks`.

The original `xxo` argument takes $`T=28`, $`d=6` and $`k=2`. Its certificate supplies
witnesses at lengths $`62` through $`67`. The next six references have the same options
and values translated by $`u`, which preserves each witness inequality. This gives another
proof of the original theorem using the same finite checks. The specialized proof is
in the {ref "verification"}[first part of the book].

{docstring Xxoxxo.Affine.xxo_endpoint_periodicity_via_affine}
