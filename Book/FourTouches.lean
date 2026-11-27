/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.Original

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Four touches suffice for the xxo references" =>
%%%
tag := "four-touches"
file := "Why-four-touches-suffice"
%%%

For the original $`\mathtt{xxo}` conjecture the shift increment is
$`u=\{0\mid *\}`. There is a smaller test than the row-width bound of
{ref "outcome-limits"}[finite-torsion stabilization]. It relies on
positivity at every exit from a particular reference cut.

# A clipping lemma for down stock

*Lemma (positive exits).* Fix a cut $`Q=\{L\mid R\}` with
$`L\ne\varnothing`, a chosen short presentation of $`-A`, and an integer
$`b\ge0`. For every follower $`F` of this form, including the form itself,
and every $`q\in L\cup R`, suppose

$$` q+F+bu>0,\qquad q+F+bu+*>0. `

Then both flags of $`Q(nu)-A-nu` are the same for all $`n\ge b`. In
particular, equalities $`Q(nu)=A+nu` for $`0\le n\le b` imply equality
for every $`n`.

Present $`-nu` as $`n` copies of down, $`-u=\{*\mid 0\}`.
After its first move a copy is either zero or star. Keep the number $`h`
of copies ever touched, and combine their current values into $`\epsilon *`
for $`\epsilon\in\{0,1\}`. This uses $`*+*=0` in the ordered game group.
One may replace the used stock by its representative $`0` or $`*`,
since equality of values preserves outcomes in each additive context.
A move in this representative star changes the parity and leaves $`h`
unchanged. Before the cut is played, a position is thus presented by
the cut $`Q(nu)`, a follower $`F`, the parity representative, and
$`n-h` untouched downs. A move in the cut leaves

$$` (q+nu)+F-(n-h)u+\epsilon *=q+F+hu+\epsilon *. `

At $`h\ge b` every such exit is positive, since adding $`(h-b)u`
preserves the two inequalities. If Left moves next, Left can leave
the cut at a positive exit. If Right moves next, a cut move hands
Left a positive game, and every other move leaves a position from
which Left can take a positive exit on the next turn. Thus this
boundary is a Left win for either starting player. The boundary in
the earlier {ref "bounded-strategies"}[sufficient strategy test] was a
declared loss. Here its outcome is justified by inequalities in the
actual game.

For $`h<b` and $`n,n'\ge b`, both positions have an untouched down.
A move there increases $`h` by one and updates the parity in the
same way in both positions. Moves in the anchor follower and in the
parity representative agree, and cut exits have equal resulting
values. Backward comparison, using the remaining touch count and
then the follower ranks, gives equality of both flags at matching
states. The root flags for $`n=b` determine all larger stocks.
Equality of game values is the second-player outcome in this
difference game. This is
{name}`Xxoxxo.Robust.translated_up_eq_of_positive_exits`.

# The reference window for xxo

Let $`W_{n,e}` have length $`n` with periodic interior
$`\mathtt{xxo}` and endpoint data $`e`. There are three interior phases
and four endpoint-color pairs, giving twelve types. Use the actual
values through length $`33` and propose a gain of $`u` per six cells
from length $`28`. Concretely, for $`n\ge28` use the representative
$`r=28+((n-28)\bmod 6)` and propose the seed value at $`r` plus
$`((n-r)/6)u`.

When the shorter parent has length $`n\ge62`, a capture leaves daughters
of total length $`n-1\ge61`, so at least one daughter has length at least
$`28` and can be extended by six cells. In the reverse direction the
parent has length $`n+6`, and the daughters total $`n+5\ge67`.
One daughter has length at least $`34` and can lose six cells while
remaining in the range beginning at $`28`. Adding or removing the six
cells preserves the interior phase and the local letters at the capture,
so the proposed option sets translate by $`u`. The comparison references
are the first six lengths in this range, $`62,\ldots,67`.

The finite data establish the following facts.

1. The $`408` endpoint shifts with longer length $`34,\ldots,67` agree with
   the proposal. These checks identify the true values with the proposal
   at every reference and every smaller length.
2. At the $`72` references, the actual left cut is nonempty and the exit
   inequalities hold with $`b=4`. The finite equalities after translation
   by $`ju` hold for $`0\le j\le4`. At $`j=0` the equality is the
   usual value equation for the reference.
3. The whole-block values are checked through eleven blocks.

The follower checks in item 2 use a certified comparison tree of value
$`-A` at each reference. The two positivity claims at a smaller pair
$`(q_0,F_0)` imply those at $`(q,F)` whenever $`q_0\le q` and
$`F_0\le F`. The checker uses this implication to share tests and
verifies both order comparisons and the recursive cover of the tree.
The clipping lemma discharges the unbounded reference obligation.

```lean
open Xxoxxo Xxoxxo.Robust in
example (n j : ℕ) (e : Ends)
    (lo : 62 ≤ n) (hi : n < 68) :
    ((actualWordCut (family n e)).translate
      (j • up)).value =
      Xxoxxo.value (family n e) + j • up :=
  original_reference_translation n e lo hi j
```

# From the references to every board

Every length at least $`68` has a representative $`r\in[62,67]` in its
residue class modulo six. At $`r` the cut evaluated with the proposal
agrees with the actual cut, since every daughter lies below $`68`.
If the long board is $`j` extensions beyond $`r`, its proposed cut
is the reference cut translated by $`ju`. The unbounded reference
comparison gives exactly the proposed value there. Induction on
board length identifies the proposed daughter values with their actual
values, and therefore identifies the parent value. This is the exact
comparison step in {name}`Xxoxxo.Robust.exact_of_translated_references`.

As a consequence, every endpoint type gains $`u` after six cells
starting at length $`28`. In a whole-block word, two more blocks
give one such extension. For $`t\ge12`, the smaller word has length
$`3(t-2)\ge30`, so the induction on block count applies. The checked
values through eleven blocks supply the initial cases for both parities,
giving $`\operatorname{val}((\mathtt{xxo})^t)=\lceil t/2\rceil u` for
all $`t`. The largest path word checked in the finite certificate for this
reproof has length $`67`.

```lean
open Xxoxxo Xxoxxo.Robust in
example (t : ℕ) :
    Xxoxxo.value (repeatXXO t) = ((t + 1) / 2) • up :=
  xxoxxo_conjecture_four_touch t
```

For the edit estimates later in the book, the same period propagates
a residual bound. The finite seed checks and the zero and one-cell
values give the initial inequalities, and subtracting
$`\lfloor n/6\rfloor u` makes them invariant under extension by six.
{name}`Xxoxxo.Robust.residual_bounds` gives the resulting band
$`-4u\le\operatorname{val}(W_{n,e})-\lfloor n/6\rfloor u\le4u` for all
lengths and endpoint types.

[Reference certificates and induction](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Original.lean) · [Finite comparison checker](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/OriginalReflection.lean)
