/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/

import VersoManual
import Book.Diagram
import Xxoxxo.Robust.GraphPath
import Xxoxxo.Game.Reduction

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Game values and the path model" =>
%%%
tag := "play"
file := "A-capture-splits-the-game"
%%%

A short normal-play game has a finite tree of options. We write
$`G=\{G^{\mathrm L}\mid G^{\mathrm R}\}`, using each superscript to range
over all moves by that player. In the disjunctive sum $`G+H`, a move
changes exactly one summand. Negation exchanges the roles of Left and
Right throughout the tree. Two trees represent the same game value when
they give the same outcome in every disjunctive sum. The two levels matter
in this proof. A comparison uses a value, whereas a certificate that names
a legal reply needs a particular tree.

# The cut made by a capture

A position consists of a finite occupied set in a simple graph, with a
black or white stone on each occupied vertex. A capture erases its source
and changes the color of its target. The target was occupied before play,
so occupation decreases by one. Vacant vertices remain vacant. Consequently
the value of disconnected occupied components is their sum.

On a path, the components are words in $`\mathtt{x},\mathtt{o}`. A capture
with source $`i` produces a pair $`(a,b)` of possibly empty words, one on
each side of the source, with the target repainted. Let $`F_p(w)` be the
list of all these pairs for player $`p`. Then

$$` V(w)=\bigl\{V(a)+V(b):(a,b)\in F_{\mathrm L}(w)
            \ \bigm|\ V(a)+V(b):(a,b)\in F_{\mathrm R}(w)\bigr\}. `

Both daughter words are shorter than $`w`, which makes this equation a
well-founded definition. It also explains two choices in the Lean model.
`fragments` enumerates legal captures, and `optionValues` accepts an
arbitrary assignment of games to words. Substituting `value` gives the
actual cut. Substituting a proposed periodic formula gives the cut used in
the subsequent induction.

```lean
open Xxoxxo in
example (w : Word) :
    value w = gameFromOptions (optionValues value w .x)
      (optionValues value w .o) :=
  value_eq_gameFromOptions w
```

For example, on $`\mathtt{xxoxxo}` the black stone at zero-based index $`3` may capture
leftward. The surviving components are $`\mathtt{xxx}` and $`\mathtt{xo}`.
The word implementation tests this particular move by computation.

```lean
open Xxoxxo in
example : ([.x, .x, .x], [.x, .o]) ∈
    fragments (repeatXXO 2) .x := by decide
```

This representation also agrees with play on the actual path graph. One
identifies a graph capture with its position and direction in the word,
decomposes the graph across the vacancy, and applies induction to the two
intervals. This proves the change of representation used in the graph-edit
and cycle theorems.

```lean
open Xxoxxo Xxoxxo.Robust in
example (w : Word) :
    Robust.value (pathGraph w.length) (pathPosition w) =
      Xxoxxo.value w := value_path w
```

# Order and the first nonzero values

The recursive comparison rule for two cuts $`G,H` is

$$` G\le H\quad\Longleftrightarrow\quad
   (\forall g\in G^{\mathrm L},\ H\nleq g)\ \land\
   (\forall h\in H^{\mathrm R},\ h\nleq G). `

Indeed, Left must be able to answer every first move by Right in $`H-G`.
An opening in $`-G` corresponds to a Left option of $`G`, and an opening
in $`H` to a Right option of $`H`. Each obstruction therefore compares one
proper follower with the other game. For short games these tests terminate,
and checking both directions decides equality. The library uses
{name}`Xxoxxo.gameFromOptions_le_iff` to certify both successful comparisons
and an explicit obstructing move when a comparison fails.

A monochromatic path has no options and hence value zero. In $`\mathtt{xo}`,
either player can leave a single stone, so $`V(\mathtt{xo})=*=\{0\mid0\}`.
On $`q=\mathtt{xxo}` the unique Left capture leaves two isolated black stones.
The unique Right capture leaves $`\mathtt{xo}` and an empty interval.
Thus $`V(q)=\{0\mid *\}=u`. The sequence for repeated whole blocks begins
$`0,u,u,2u,2u`. In particular the first two joins exhibit different marginal
changes, although the stones added at the join are identical.

:::Book.firstBoards
:::

The order test also justifies the removal of dominated options. If Left
can reach $`a` or $`b` with $`a\le b`, retaining $`b` suffices. The
retained move rules out the shortened game being at most $`b`, hence also
being at most $`a`. The discarded move creates no obstruction in the
comparison with the shortened game. Reversing the order gives the rule
for Right. This reduction will be used when a cut acquires extra options
from a summand.
