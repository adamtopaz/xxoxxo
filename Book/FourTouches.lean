/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.Original

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Why four touches suffice" =>
%%%
tag := "four-touches"
%%%

For one of the twelve `xxo` endpoint types, fix a reference length between
$`62` and $`67`. Write $`A` for the actual game at that length and $`L,R` for
its options. The splitting argument translates the two option sets by one up
per six cells. We still need to decide whether

$$`Q_n=\{L+nu\mid R+nu\}=A+nu`

for arbitrarily many six-cell extensions. The difference game
$`Q_n-A-nu` puts both sides on one board. To prove equality, the second player
must win regardless of which player starts.

# Count the copies that have been used

Present $`-nu` as $`n` separate copies of down. After its first move, a copy
of down has become zero or star. Moves in an existing star can remove it.
So, before anyone plays in $`Q_n`, the history of this stock has just two
relevant numbers. Let $`h` count the copies ever touched, and record the parity
of the stars they still contain. There are $`n-h` untouched downs. Moves in
$`-A` have left a follower $`F`, possibly $`-A` itself.

Now play in the cut, to $`q+nu`. The untouched downs cancel the corresponding
ups. The resulting game is precisely

$$`q+F+hu+\epsilon *,\qquad \epsilon\in\{0,1\}.`

This is the point of counting touches. A second move in a used copy changes
the parity, but cannot put an untouched copy back into the stock.

# Stop the comparison at the boundary

Assume that every exit $`q` and every follower $`F` gives a strictly positive
game in the displayed formula for $`h=b` and both parities. Positivity of up
preserves those inequalities at every larger $`h`. Assume also that the cut
has a Left option. At the boundary Left to play can open the cut and win.
If Right opens it first, Right hands Left a positive game. If Right moves
elsewhere, the new follower and parity still satisfy the exit inequalities,
and Left can open the cut next.

Before the boundary, every stock with $`n\ge b` offers a fresh down exactly
when the stock with $`n=b` does. Compare these games move for move up to the
boundary. Follower moves agree, used stars give identical moves, and opening
the cut gives identical outcomes. The boundary argument then gives identical
winning flags at the root. Checking both orders at $`0,\ldots,b` proves equality
for every $`n`. In this application $`b=4`.

{docstring Xxoxxo.Robust.translated_up_eq_of_positive_exits}

The Lean theorem accepts a finite presentation of the anchor as an arena.
Its reachable nodes supply the quantifier over $`F`. The two exit tests account
for both parities, and the hypothesis on the finite initial comparisons is an
equality of actual game values. The proof recovers the latter equality for a
large stock by proving the two inequalities against zero. [Clipping proof](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Clipping.lean)

# From a reference to the original row

There are six reference lengths and twelve endpoint types, hence $`72` cuts.
For a parent of length $`n+6`, the two daughters together have length $`n+5`.
If $`n\ge62`, they cannot both have length at most $`33`. One daughter can
therefore lose six cells and remain in the range starting at $`28`. The forward
insertion uses the same count on the shorter board. Apply the comparison at
the reference and induct on the lengths of the daughters to identify the
proposed value with the true value at each subsequent length.

The finite obligations are the $`408` seed shifts from $`34` through $`67`,
the exit inequalities and initial comparisons at the $`72` references, and
the whole-block values through eleven blocks. A step of two `xxo` blocks is
six cells, exactly the shift just proved. The whole row therefore gains one
up at each such step, which gives $`\lceil t/2\rceil u` for all $`t`.

# Replaying this particular proof

{name}`Xxoxxo.Robust.original_reference_translation` quantifies over every stock
size at a reference. The certificate supplies a short form for the negative
anchor. Follower tests can be shared across references. When one tested pair is
below another, monotonicity lets the checker reuse its strict positive lower
bound. Every such comparison is itself checked in Lean.
{name}`Xxoxxo.Robust.exact_of_translated_references` carries the result out of
the reference window. The resulting endpoint theorem and the whole-row theorem
can be used independently of the original proof.

{docstring Xxoxxo.Robust.endpoint_periodicity_four_touch}

{docstring Xxoxxo.Robust.xxoxxo_conjecture_four_touch}

[Application and induction](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Original.lean) · [Finite comparison checker](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/OriginalReflection.lean)
