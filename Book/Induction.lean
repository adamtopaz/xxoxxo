/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual

open Verso.Genre Manual

#doc (Manual) "From finite checks to every length" =>
%%%
tag := "induction"
%%%

There are two questions to settle on short rows. Do the proposed labels give the true
values? And can we find the two moves required by the lifting argument? Everything
beyond these finite ranges follows from the geometry of a cut and the order of games.

:::table +header (align := left)
*
  * Boards
  * Assertion
  * Count
*
  * $`34\le n\le73`, all types
  * $`g_n^\tau=g_{n-6}^\tau+u`
  * 480 equalities
*
  * $`62\le n\le67`, all types
  * One witness for each player
  * 144 comparisons
*
  * $`0\le t\le24`
  * The formula on $`(\mathtt{xxo})^t`
  * 25 equalities
:::

To evaluate one position exactly, enumerate the captures for each player, evaluate the
two shorter words they produce, and add their values. This gives a pair of option lists.
The same short words and game sums recur many times. They can be shared, and a game
can be replaced by any simpler presentation after verifying both directions of the
{ref "play"}[order test]. A witness check has a different shape. It selects a legal
move and needs only the specified direction of the comparison.

# The induction step

Through length $`33` the labels agree with the true values by definition. The 480
shift equalities extend that agreement through length $`73`, one residue class modulo
six at a time. Now fix $`n\ge74` and assume agreement at every smaller length, for
every endpoint type. Set $`m=n-12`. There is a unique $`h\in[62,67]` and a
nonnegative integer $`j` such that $`m=h+6j`.

Start with a witness pair on the reference board of length $`h`. Repeatedly applying
the option-set shift translates these options by $`ju` to options on the board of
length $`m`. The values used for their fragments are correct by induction because
every capture leaves shorter fragments. The board values themselves satisfy
$`g_m^\tau=g_h^\tau+ju` by the label formula and the same induction hypothesis.
Adding $`ju` to each witness inequality therefore proves it at length $`m`.

From $`m` to $`n=m+12` the option sets shift twice, so they translate by $`2u`.
All fragments on the length-$`n` board are still shorter than $`n`, even though its
own value is the one we are trying to find. With the transported witnesses the
{ref "lifting"}[lifting lemma] now yields $`g_n^\tau=g_m^\tau+2u=C(W_n^\tau)`.
This completes the strong induction. Since the labels rise by $`u` every six cells
from length $`28` onward, so do the true values.

For the very first induction step, $`n=74` gives $`m=h=62`. The witnesses come
straight from the reference board. At $`n=80` we instead have $`m=68` and $`h=62`,
so the witnesses travel one six-cell step before they are used. These two steps
explain the endpoints of the finite ranges in the table.

# Recover the conjecture

A nonempty row of $`t` whole blocks has length $`3t`, phase $`1`, left endpoint
`x` and right endpoint `o`. If $`t\ge25`, dropping two blocks removes six cells and
leaves a shorter row of the same type, well above the 28-cell threshold. Thus the
value with $`t` blocks exceeds the value with $`t-2` blocks by $`u`. Meanwhile

$$`\left\lfloor\frac{t+1}{2}\right\rfloor
  =\left\lfloor\frac{(t-2)+1}{2}\right\rfloor+1.`

The last row of the table starts this recurrence for both parities. It includes the
empty board, whose value is zero. This proves the formula for every $`t\in\mathbb N`.
