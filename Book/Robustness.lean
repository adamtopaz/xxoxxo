/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.GraphPath
import Xxoxxo.Robust.MixedMotifs
import Xxoxxo.Robust.OneWhite
import Xxoxxo.Robust.OrderUnit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What survives a change of board?" =>
%%%
tag := "robust-clobber"
%%%

Consider two ways to alter a long row of `xxo` blocks. Add six stones in phase, or
flip the color of one stone halfway along the row. The first operation eventually
adds exactly one up, $`u=\{0\mid *\}`, where star is $`*=\{0\mid0\}`. The second
can change the legal captures on both sides of the flipped stone. A bound in
Conway order controls the change even in sums with other games.

# Start from the occupied graph

View a position as a finite set of occupied vertices of a host graph together
with the color at each occupied vertex. A capture uses an edge between opposite
colors. It deletes the source and repaints the target. The vacated vertex will
never take part in play again. The two directions on a bichromatic edge give
one move to each player. This remains true after every capture, so a position
and all its followers are _dicot_.

In Lean, {name}`Xxoxxo.Robust.Legal` records the source, target, colors and
adjacency. {name}`Xxoxxo.Robust.form` builds the game tree by recursion on the
occupied count. {name}`Xxoxxo.Robust.value` passes to the game value, where two
different trees can be equal. Relabeling the occupied vertices preserves the
value by {name}`Xxoxxo.Robust.value_congr`.

If the occupied vertices split into two parts with no edge between them, every
capture occurs entirely in one part. The same separation holds afterward.
Induction identifies the options with those of a disjunctive sum. Applying
this to the two sides of a vacancy proves {name}`Xxoxxo.Robust.value_path`,
which identifies the graph and word evaluators on every occupied path.

{docstring Xxoxxo.Robust.value_eq_add_restrict}

# Bound the value of a dicot

The birthday of a graph game tree is at most its occupied count. For a dicot
of birthday $`b`, both $`-3bu` and $`3bu` are bounds. To see the upper bound,
present $`ku` as $`k` separate ups. For $`k>0`, the Left option is $`(k-1)u`
and the Right option is $`(k-1)u+*`. At birthday zero the game is zero.
For $`b>0`, induction bounds every Left option by $`3(b-1)u<3bu`.
The dicot also has a Right option of value at most $`3(b-1)u`. That option
is below $`(3b-1)u+*` because $`2u+*>0`. These comparisons give the upper
bound by the Conway cut test. Negation gives the lower bound.

Lean bounds a dicot of birthday at most $`b` by $`b+2` ups in either
direction, using comparison with a stock of ups in the presence of a nimber.
{name}`Xxoxxo.Robust.birthday_form_le_card` and
{name}`Xxoxxo.Robust.graph_value_bound` give the estimates for an occupied
graph, including the empty position.
[Birthday bounds](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/GraphBound.lean)

# Bound the change from one reference surgery

Start with disjoint clean reference paths. Each path uses a nonconstant
two-color motif $`i` of length at most $`p`. Let $`H_i(n)` be the value of
one such path of length $`n`, with any phase and either color at each end.
For a positive step length $`d_i` and an increment $`D_i`, assume

$$`-M_i u\le H_i(n)-\lfloor n/d_i\rfloor D_i\le M_i u,
\qquad -c_i u\le D_i\le c_i u.`

The estimate includes paths of length zero and one, both of value zero.
A common exact step and increment across all endpoint types give the residual
bound once finitely many normalized seed values have been bounded.

Erasing one reference vertex leaves fragments with total length $`n-1`.
The sum of their length quotients is either the parent's quotient or one
less. The parent and the two fragments contribute three residuals, and
the newly exposed endpoints may take either color. Thus the reference
sum changes by at most $`Eu` in either direction, where
$`E=\max_i(3M_i+c_i)`. Any uniform upper bound on that maximum works.
{name}`Xxoxxo.Robust.split_within_of_residual` proves the estimate for one
split. {name}`Xxoxxo.Robust.PathMotif` records the hypotheses for each motif.
[Reference surgery](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/PathSurgery.lean)

# Charge the edits

Make the actual graph by recoloring reference vertices and adding edges.
The two positions begin on the same occupied set. Put $`L=p+2`. Charge
each changed color for its closed radius-$`L` ball in the occupied actual
graph. Charge each added edge for the union of the balls about its
endpoints. Count an edge mark once. A vertex in several mark regions
contributes once to each region. Write $`r` for the sum, $`G` for the
actual value, and $`H` for the sum of the reference values. The bound is

$$`H-Cr\,u\le G\le H+Cr\,u
\qquad\text{for }C\ge\max(2E,E+3).`

To keep the occupied sets aligned after an actual capture, erase its
source from both positions. If the capture uses a reference edge, repaint
the target in both positions. The target is a newly exposed endpoint
of a reference path. On an added edge, leave the target's reference
color as it was. This reference surgery stays in the clean family and
has the bound just proved.

Deleting a vertex cannot shorten distances. On a reference-edge move,
any color discrepancy at the source disappears and a discrepancy at the
target is repainted away. An old mark whose region contains the deleted
source either disappears or loses that vertex from its region. On an
added-edge move, the used edge disappears. If its target gains a color
mark, the target's new ball lies in the old union for the edge with the
source removed. The charge therefore stays the same or decreases. It
drops by at least one if the source lies in a mark region or the capture
uses an added edge. {name}`Xxoxxo.Robust.editCharge_capture` proves both
statements.
[Charge under captures](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/ChargeMove.lean)

# Find a move that lowers the charge

Work in a connected actual component with at least one mark and a
bichromatic edge. Choose a shortest walk from any marked vertex or endpoint
of a marked edge to any vertex incident to a bichromatic edge. If the walk
had length at least $`L`, its last $`L` vertices would be distinct and free of
marks, since starting at any later mark would shorten it. The edges along
this interval would be reference edges, and all its vertices would have
the same color, since reaching a bichromatic edge any earlier would also
shorten it. The reference colors would agree with the actual ones. After
discarding the two ends of the interval, at least $`p` consecutive reference
cells remain. They include a full period and therefore both colors.

The walk consequently has length at most $`L-1`. Both ends of the
bichromatic edge it reaches are within distance $`L` of the chosen mark.
The two players can capture in opposite directions across that edge.
Each player therefore has a capture whose source lies in a mark region.
{name}`Xxoxxo.Robust.repair_moves_exist` gives this argument.

If the connected actual component is monochromatic, take a shortest
walk from the marks to any occupied vertex. The same interval argument
applies, now because the actual component has just one color. Thus the
mark regions cover every occupied vertex. The actual value is zero,
and the birthday estimate bounds the reference value by $`3ru` in
either direction. In Lean this terminal case needs only $`C\ge3`, which
follows from $`C\ge E+3`.
{name}`Xxoxxo.Robust.covered_of_monochrome` gives the covering argument.
[Shortest paths and repair](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Repair.lean)

# Match the options

Induct on the occupied count to show $`G\le H+Cr\,u`. Both values and the
charge add across different actual components. An unmarked component
agrees with its reference. A marked monochromatic component has the
bound just proved. The remaining case is a marked connected component
in which both players have moves. Its charge is positive.

A capture along a reference edge with matching endpoint colors has a
partner in the other graph. Its reference surgery is exactly that
partner's capture. Induction and the nonincrease of charge bound the
actual follower by the reference follower plus $`Cr\,u`. For Conway
comparison, every Left option of $`G` needs a greater or equal Left
option of $`H+Cr\,u`, and every Right option of $`H+Cr\,u` needs a
smaller or equal Right option of $`G`. The matching captures give these
comparisons for both players. Use repair for the remaining options.

* An unmatched Left capture in the actual graph uses an added edge or
  touches a color discrepancy. In the latter case the source is at
  distance at most one from that mark. In both cases the charge drops.
  By induction the option is at most $`H+(E+C(r-1))u`.
  Match it with the Left move to $`H+(Cr-1)u` in the up stock.
  The requirement $`C\ge E+3` also gives the needed $`C\ge E+1`.
* An unmatched Right capture in the reference gives an option worth at
  least $`H-Eu` before adding the stock. Use a Right repair move in the
  actual graph, of value at most $`H+(E+C(r-1))u`. The condition
  $`C\ge2E` puts the repair below the reference option plus $`Cr\,u`.
* The Right move in the up stock gives $`H+(Cr-1)u+*`. The same repair
  is at most $`H+(Cr-3)u` by $`C\ge E+3`, so $`2u+*>0` gives the
  comparison.

Negating both cuts exchanges Left and Right and gives the lower bound.
{name}`Xxoxxo.Robust.StabilityData.stability` is the cut induction.
{name}`Xxoxxo.Robust.ReferenceModel.graph_edit_stability` supplies the
graph instance. {name}`Xxoxxo.Robust.periodic_network_stability` builds
the reference model by numbering the clean paths consecutively in an
ambient path with the edges between them omitted. The actual graph may
add any edges.
[Graph comparison](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/GraphStability.lean) · [Periodic hypotheses](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/PathNetworks.lean)

# Lengthen the reference paths

If the maximum occupied degree is $`\Delta`, a radius-$`L` ball has at most
$`(\Delta+1)^L` vertices. With $`k` color marks and $`s` edge marks, the
charge is at most $`(\Delta+1)^L(k+2s)`. Replacing the edges of a fixed
finite graph by independently lengthened periodic chains gives one reference
path per chain interior and one singleton per junction. The degree, the
number of reference paths, and the number of edges needed to join them
all stay bounded. With one bounded residual per path, the value stays
within a fixed number of ups of the sum
$`\sum_j\lfloor n_j/d_{i_j}\rfloor D_{i_j}`, where path $`j` has length
$`n_j` and motif $`i_j`. The estimate gives an error of $`o(N)u` in either
direction along a bounded-degree sequence with these same motifs, $`N` occupied
vertices, and $`o(N)` reference paths and marks.
{name}`Xxoxxo.Robust.reference_pieces` identifies the reference components.
{name}`Xxoxxo.Robust.network_increment_estimate` combines their residuals
with the degree bound. {name}`Xxoxxo.Robust.sublinear_network_error`
gives the sublinear bound for the error count.
[Network bounds](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/NetworkRate.lean)

For `xxo`, Lean checks the residual on seeds through length $`33` and
extends it by the six-cell shift. {name}`Xxoxxo.Robust.residual_bounds`
gives $`d=6`, $`D=u`, $`M=4` and $`c=1`. Take $`E=13`, $`C=30` and $`L=5`. A radius-five
ball on a path has at most eleven vertices, so $`k` color changes cost
at most $`330ku` in either direction. For fixed words $`A,B`, choose the
reference phase to agree with the repeated core of $`A(\mathtt{xxo})^tB`.
Only the $`m=|A|+|B|` decoration cells can disagree. The reference length
is $`3t+m`, so its floored length quotient differs from $`\lceil t/2\rceil`
by at most $`\lceil m/6\rceil+1`. With the four-up residual, the final error
is at most $`(330m+\lceil m/6\rceil+5)u`.
{name}`Xxoxxo.Robust.xxo_word_stability` and
{name}`Xxoxxo.Robust.decorated_xxo_bound` give the two estimates.
{name}`Xxoxxo.Robust.xxo_sublinear_leading` gives the unchanged leading
term and eventual positivity when the number of recolorings is sublinear
in the growing path length.
[Explicit xxo bounds](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/XXOStability.lean)

# Hold density fixed and change the leading rate

The motifs `xxo` and `xxxxoo` both have black density $`2/3`. A row of
whole `xxo` blocks has a leading rate of one up per six cells. Every
whole-block `xxxxoo` path has value zero by the even-run theorem.
Joining two such paths requires at most one added edge. At length
$`N=6m` with $`m>0`, choose $`j=\lfloor\lambda m\rfloor` for any $`0\le\lambda\le1`.
Take $`2j` copies of `xxo` and $`m-j` copies of `xxxxoo`. The joined path
still has black density exactly $`2/3`, and its value differs from
$`\lfloor\lambda N/6\rfloor u` by at most $`29376u` in either direction.
The bound is uniform in $`m` and $`\lambda`.
{name}`Xxoxxo.value_evenRunWord` gives the zero value, and
{name}`Xxoxxo.Robust.mixed_motifs_fraction` gives the joined estimate.
[Mixed motifs](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/MixedMotifs.lean)

The two-color hypothesis matters when finding repair moves. An all-black
path has value zero. Recolor its final stone white. For $`n\ge2`, the value
becomes $`(n-2)u+((n-1)\bmod 2)*`. The effect of this one recoloring grows
with the path. {name}`Xxoxxo.oneWhite_end` gives the end-stone formula.

# Measure the error in ups

For natural numbers $`m,n` with $`n>0`, the ratio $`m/n` bounds $`V`
if $`-mu\le nV\le mu`. The order-unit seminorm is

$$`\lVert V\rVert_u=\inf\{\,m/n\mid n>0,\ -mu\le nV\le mu\,\}.`

For witnesses $`m_1/n_1` on $`V` and $`m_2/n_2` on $`W`, multiply
the first pair of inequalities by $`n_2` and the second by $`n_1` and
add them. The resulting witness for $`V+W` has denominator $`n_1n_2` and
numerator $`m_1n_2+m_2n_1`. Taking the infima gives the triangle
inequality. The birthday bound makes the seminorm finite on every short
dicot. Lean takes the infimum in the extended nonnegative reals, so a game
without a rational witness has seminorm infinity. The game $`1` is one
example, since every finite stock of ups is below $`1`. The seminorm is
unchanged by negation and scales by $`k` when a game is repeated $`k` times.
Its value on up is one, and its value on star is zero because two stars cancel.

The network bound itself gives a witness with denominator one, so
$`\lVert G-H\rVert_u\le Cr`.
{name}`Xxoxxo.Robust.upSeminorm_add_le` proves the triangle inequality.
{name}`Xxoxxo.Robust.upSeminorm_nsmul` gives scaling,
{name}`Xxoxxo.Robust.upSeminorm_short_dicot_lt_top` gives finiteness, and
{name}`Xxoxxo.Robust.Within.upSeminorm_sub_le` converts the two-sided
comparison to a seminorm estimate.
[Order-unit seminorm](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/OrderUnit.lean)

# What an exact comparison needs

The network argument bounds the change in the entire game. To prove an
exact shift, compare options. Once the two fragments together have
enough cells, six cells can be inserted in one fragment away from the
capture. The longer board's options then agree with the options obtained
by translating the shorter cut. A separate game argument determines the
value of that cut. The {ref "affine-comparison"}[comparison theorem]
and the {ref "four-touches"}[four-touch proof] give two ways to do it.
