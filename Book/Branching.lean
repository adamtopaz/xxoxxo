/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.ForkPeriod
import Xxoxxo.Robust.Bipartite

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Exact values on branching graphs" =>
%%%
tag := "branching-graphs"
file := "Exact-values-away-from-the-path"
%%%

The {ref "robust-clobber"}[edit estimate] allows arbitrary added edges.
Two particular graph structures give exact values. A hub can carry a
saturated stock of pendant leaves, and a complete bipartite host turns a
conserved residue into a value formula.

# Pendant saturation

*Lemma.* Fix an occupied hub, its color, and the occupied position in the
external graph. Fix a color $`\ell` for the pendant stock. Let $`b` be the
number of pendant leaves of the opposite color, $`d` the number of occupied
external neighbors of the hub, and $`\epsilon` be one if the hub is opposite
to $`\ell` and zero otherwise. With $`b` fixed, all stocks of $`s\ge b+d+\epsilon`
leaves of color $`\ell` give the same value.

_Proof._ Couple two positions satisfying the bound by matching leaves by
color. A leaf of color $`\ell` moving into the hub spends one leaf and
changes $`\epsilon` from one to zero. When a leaf of the other color or
an external neighbor moves into the hub, $`b` or $`d` falls by one, which
pays for a possible increase in $`\epsilon`. Captures elsewhere can only
decrease $`d`. A move out of the hub vacates it and isolates every
remaining leaf. In both positions the same choices remain available before
the hub disappears, and afterward the isolated leaves have value zero.
Induction on the sum of the occupied counts identifies both option sets.

```lean
#check Xxoxxo.Robust.pendant_saturation
```

# A periodic fork

*Theorem.* Attach $`k\ge1` black leaves to a black hub, and extend a path
from the hub with colors $`(\mathtt{oxx})^t` read outward. Its value is
$`\lceil t/2\rceil u` for all $`t\ge0`.

Here $`b=0`, $`d\le1`, and $`\epsilon=0`. The lemma identifies the
value for every positive pendant count. Read the one-leaf path from
its leaf through the hub. The word is $`\mathtt{xx}(\mathtt{oxx})^t`,
of length $`3t+2` with endpoint type $`(1,\mathtt{x},\mathtt{x})` for
the motif $`\mathtt{xxo}`. The twelve bases cover $`0\le t<12`.
For $`t\ge12` the shorter word has $`3(t-2)+2\ge28` cells, so the
ordinary endpoint theorem adds one up when two blocks are appended.
This gives the ceiling in {name}`Xxoxxo.Robust.fork_value_via_path`.

The two-pendant proof works directly with black pendants and establishes
a shift for four types with arbitrary colors at the hub and the far
endpoint. The arm interior begins at phase two in `xxo`.
Measure length $`n` by the total vertices, including
the hub and both leaves. A capture in the arm away from the hub gives an
ordinary path and a smaller fork. A leaf entering the hub gives a path
with a two-letter cap. Vacating the hub leaves a path and isolated
stones. Entering the hub from the arm leaves a bounded star-shaped
component and a path. The phase-preserving insertion and deletion in a
long surviving part gives the option translation from length $`62`,
with follower shifts proposed from length $`28`.

The certificate supplies $`160` shift equalities at new lengths
$`34,\ldots,73` for the four types. The $`24` references at lengths
$`62,\ldots,67` each have two witnesses for lifting by $`2u`. The next
six lengths inherit them under translation by $`u`. Induction gives the
six-vertex shift from total length $`28`, or arm length $`25`. For whole
blocks the total length is $`3t+3`. The $`24` direct bases cover
$`0\le t\le23`. Adding two blocks adds six vertices and one up. This
gives the ceiling for the two-leaf family, and the pendant lemma transfers
it to every $`k\ge1`.

```lean
#check Xxoxxo.Robust.fork_graph_periodicity

open Xxoxxo Xxoxxo.Robust in
example (k t : Nat) (hk : 1 ≤ k) :
    (blockFork k t).graphValue = ((t + 1) / 2) • up :=
  Xxoxxo.Robust.fork_value k t hk
```

The theorem concerns the actual occupied graph. The move correspondence
certifies that the finite fork recurrence has the same value.
[Fork induction](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/ForkPeriod.lean)

# Complete bipartite positions

*Theorem.* On a complete bipartite host, suppose the total black and white
counts are equal. Let $`s` be black minus white on the first side minus
black minus white on the second side. The value is $`0` if
$`s\equiv0\pmod3` and $`*` otherwise. In particular $`K_{n,n}` with a
black side and a white side is zero exactly when $`3\mid n`.

_Proof._ Let $`d` be the total black-minus-white count. A Left capture
changes $`d` by $`+1`, since it erases one black stone and changes a white
stone to black. The two changes take place on opposite sides and reinforce
each other in the signed count $`s`, changing it by $`+3` or $`-3`. Right
reverses the changes. Thus $`s\bmod3` is conserved on every bipartite graph.

Completeness implies that at a terminal position either all stones occupy
one side or every stone has the same color. When $`|d|\le1`, the latter
case has at most one stone, so every such terminal state satisfies
$`s=\pm d`.

From a balanced zero-residue state, a first capture gives $`d=\pm1` and
still has zero residue, so it leaves another capture available. Any reply
restores balance and reaches a smaller zero-residue state. Induction gives
value zero. At nonzero residue a balanced board admits a capture. An
opening either leaves a terminal state or each reply reaches a smaller
balanced board of value star. Thus the first mover wins.

For the exact comparison in the latter case, add one star. An opening in
the added star lets the second player move first on the board. A terminal
board opening leaves the added star available to take. Otherwise a board
reply leaves a smaller star-valued board alongside the added star. In
all cases the second player wins, so the board has value star.

```lean
#check Xxoxxo.Robust.residue_capture
#check Xxoxxo.Robust.balanced_bipartite_value
```

The fork has an exact affine shift. The next
{ref "no-affine-tail"}[path family] shows that even ordinary linear
Clobber can have no additive period.
