/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Book.Diagram

open Verso.Genre Manual
open Book

#doc (Manual) "Twelve types of fragment" =>
%%%
tag := "endpoints"
%%%

A move can destroy the `xxo` pattern at a newly exposed end. In the example `xxx·xo` the
left fragment ends in a black stone where the old path had a white one. Look one cell
inward, though, and all surviving interior stones still follow the old pattern.

For a length $`n\ge2`, prescribe the first and last colors $`a,b` independently. For the
interior, choose one of the three phases $`s=0,1,2` of $`p=(\mathtt{x},\mathtt{x},\mathtt{o})`.
The word $`W_n^{s,a,b}` has $`a` at cell zero, $`b` at cell $`n-1`, and $`p(s+i-1)` at
each interior cell $`i`, with the argument of $`p` taken modulo three. For instance,
$`W_6^{1,\mathtt{x},\mathtt{o}}` is `xxoxxo`. There are twelve choices of
$`\tau=(s,a,b)` at each length. Very short words can have several descriptions.

Write $`g_n^\tau` for the value of this word. Our stronger theorem is

$$`g_{n+6}^\tau=g_n^\tau+u \qquad (n\ge28).`

# Label first, prove later

The proof needs to shift options before it knows the values of all long words.
Give each such word a _provisional value_ $`C`. At lengths below 28 use the true value.
For $`n\ge 28` write $`n=n_0+6j` with $`28\le n_0\le33` and set
$`C(W_n^\tau)=g_{n_0}^\tau+ju`. Words of length zero and one have label zero.
Adding six to a length at least 28 therefore raises its label by $`u` by definition.

For player $`P` let $`\mathcal O_P(n,\tau)` contain $`C(V)+C(Z)` for each legal move
with resulting fragments $`V,Z`. We will show that if $`n\ge62` then

$$`\mathcal O_P(n+6,\tau)=\{\,q+u:q\in\mathcal O_P(n,\tau)\,\}.`

# Keep the capture, resize one fragment

Suppose a move starts at cell $`i` and goes one cell left or right. The fragment lengths
are $`i` and $`n-1-i`. To grow the left fragment, move the source and the target six
places to the right in the longer word. To grow the right one, leave them in place.
In either case keep the direction of capture.

For example, on the 62-cell word of type $`(1,\mathtt{x},\mathtt{o})` Left can move from cell 31 to
cell 32. Six new cells on the left move the capture to cells 37 and 38. Six on the
right keep the capture at 31 and 32.

:::resizedCapture
:::

Choose a fragment of length at least 28 to grow. The distances to the endpoint on the
unchanged side stay fixed. On the resized side, even the target is far from the outer
endpoint. Thus any endpoint involved in the capture uses the same prescribed color,
and any involved interior cell keeps its color because the index changes by zero or six.
In particular the same player has a legal capture.

The left fragment retains interior phase $`s`. Its new last cell is the moved stone if
the capture went left, or the old neighbor otherwise. The right fragment has phase
$`s+i+1` modulo three and the corresponding rule for its first cell. Growing one side
preserves both endpoint descriptions. On the unchanged side even a fragment of zero or
one cell causes no difficulty. It follows that precisely one fragment label increases by
$`u`.

There is enough room to do this in both directions. On the shorter board the fragment
lengths sum to $`n-1\ge61`, so one is at least 28. On the longer board they sum to
$`n+5\ge67`, so one is at least 34. Shrinking that side by six leaves the required
28 cells. This proves both inclusions of the option-set equality. Several moves can
give the same sum, so equality of the sets is exactly what the argument needs.

We have gained one $`u` on every option. To turn this into a statement about the whole
game, we must also account for the moves that a player could make _in the added game_.
