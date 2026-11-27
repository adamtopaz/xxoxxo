/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.MixedMotifs
import Xxoxxo.Robust.OneWhite
import Xxoxxo.Robust.OrderUnit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Stability under graph edits" =>
%%%
tag := "robust-clobber"
file := "What-survives-a-change-of-board___"
%%%

Write $`u=\{0\mid *\}` for up and $`*=\{0\mid0\}` for star. An edit to a
periodic path can change the legal captures. The bound below controls its
effect in Conway order, so it also applies in the presence of any other game.

# Graph Clobber

A position consists of a finite occupied set in a simple graph and a color at
each occupied vertex. A capture carries the mover's stone across an edge to
an occupied vertex of the opposite color, vacating the source. The two
directions on a bichromatic edge give one move to each player. This remains
true at every follower, so the position is dicot. The occupied count bounds
the birthday of the game tree.

*Lemma.* The value of a position with $`b` occupied vertices lies between
$`-3bu` and $`3bu`. Values add over disconnected occupied parts.

_Proof._ For the upper bound, present $`ku` as $`k` separate ups, with Left move
to $`(k-1)u` and Right move to $`(k-1)u+*` when $`k>0`. At birthday zero the
game is zero. At birthday $`j>0`, induction bounds every Left option of the
dicot by $`3(j-1)u<3ju`. Its Right options are nonempty, and one of them is at
most $`3(j-1)u`, below the stock's Right option $`(3j-1)u+*` since
$`2u+*>0`. Conway comparison gives the upper bound and negation gives the
lower bound. Lean also proves the birthday estimate $`(j+2)u` in either
direction by comparing against a stock in the presence of a nimber.

For additivity, a capture acts entirely in one occupied part. After the
capture the parts are still separated, so induction on occupation identifies
the options with those of the disjunctive sum. On a path, the vacancy
separates both surviving intervals. This identifies graph play with the
word evaluator.

```lean
example (w : Xxoxxo.Word) :
    Xxoxxo.Robust.value (Xxoxxo.Robust.pathGraph w.length)
      (Xxoxxo.Robust.pathPosition w) = Xxoxxo.value w :=
  Xxoxxo.Robust.value_path w
```

# Periodic references and edit charge

*Theorem.* Start with a disjoint union of reference paths. Each uses a
two-color motif $`i` containing both colors and of length at most $`p`.
For every length $`n`, including zero and one, and every phase and choice
of endpoint colors, assume its value $`H_i(n)` satisfies

$$`
-M_i u\le H_i(n)-\lfloor n/d_i\rfloor D_i\le M_i u,
\qquad -c_i u\le D_i\le c_i u,\qquad d_i\ge1.
`

Take a uniform bound $`E\ge 3M_i+c_i` for all motifs. Form an actual graph
on the same occupied set by changing colors and adding edges. Set
$`L=p+2`. Charge each changed color the size of its closed radius-$`L` ball
in the occupied actual graph. Charge each added edge the size of the
union of the balls at its endpoints. Count an edge mark once and count
a vertex separately for each mark that charges it. If $`r` is the resulting
charge, $`H` is the sum of clean reference values, and $`G` is the actual
value, then

$$`H-Cr\,u\le G\le H+Cr\,u
\qquad\text{for }C\ge\max(2E,E+3).`

The formal reference graph is a subgraph of a consecutively numbered path.
Each reference interval has a motif label, constant along its edges.
Only interior colors are prescribed. The actual graph may add an edge
between any two vertices.

```lean
#check Xxoxxo.Robust.periodic_network_stability
```

# Repair and comparison

*Reference surgery.* Erase the source of an actual capture from the
reference as well. If the capture uses a reference edge, repaint its
target, which is an endpoint after deletion. For a capture
across an added edge, leave the target's reference color unchanged.
The source interval splits into two intervals with the original motif
label. Each surviving interior still follows that motif, with its
phase determined by its starting index. The endpoint freedom allows
the repainting and any newly exposed colors. The two fragment lengths
sum to $`n-1`. Flooring their quotients separately
loses zero or one increment. With three residuals, the reference value
changes by at most $`(3M_i+c_i)u` in either direction.

*Charge.* Removing a vertex cannot shorten a distance. On a reference-edge
capture the source disappears and the target receives the same color in
both positions. Surviving marks can only lose vertices from their regions.
On an added-edge capture, the target can acquire a new color mark. Its new
ball fits inside the disappearing edge's old region with the source removed.
Thus charge never increases. It strictly decreases if the edge was added
or the source lay in any marked region.

*Repair moves.* In a marked connected component with a bichromatic edge,
minimize the path length over all pairs consisting of a mark center and a
vertex incident to a bichromatic edge. Mark centers are changed vertices
and endpoints of added edges. A shortest path of length at least $`L`
would end with $`L` distinct vertices containing no mark center, since
starting at a center in the suffix would shorten the path. Consecutive
vertices in that suffix must have the same actual color, since an earlier
bichromatic edge would give a shorter path to such a vertex.
The suffix uses only reference edges and its colors agree with the
reference. Discarding the two ends leaves a full period containing both
colors, a contradiction. The path has length at most $`L-1`, so both ends
of the bichromatic edge it reaches belong to the same marked region.
Each player has a capture across this edge that strictly decreases charge.

In a marked monochromatic component, fix an arbitrary vertex and
minimize the path length to it over all mark centers. The same suffix
argument works because all actual colors already agree. Thus every vertex
belongs to a marked region. The actual value is zero, and the reference
has at most $`r` occupied vertices, so the dicot bound gives the estimate
with $`C\ge3`.

```lean
#check Xxoxxo.Robust.editCharge_capture
#check Xxoxxo.Robust.repair_moves_exist
```

*Option comparison.* Induct on occupied count to show $`G\le H+Cr\,u`.
Every reference edge is also an actual edge. Restricting to the occupied
actual components therefore splits the reference as well. The restrictions
keep its intervals and colors, and the charge and both values add across
the components.
An unmarked component agrees with its reference, and a marked terminal
component satisfies the preceding bound. In a mixed marked component,
$`r>0`. A capture using a reference edge with matching colors at both endpoints
matches a capture in the other position. Induction bounds the actual
follower by the reference follower plus $`Cr\,u`.

To compare the cuts, dominate each Left option of $`G` by a Left option of
$`H+Cr\,u`, and find a smaller or equal Right option of $`G` for each Right
option of the sum. Matched captures take care of both requirements on
their respective sides. Three cases remain.

* An unmatched actual Left capture uses an added edge or touches a
  changed color. The source is within one edge of the discrepancy in the
  latter case. Its charge drops, so its value is at most
  $`H+(E+C(r-1))u`. The Left move in the up stock gives $`H+(Cr-1)u`,
  which suffices since $`C\ge E+1`.
* An unmatched reference Right capture has value at least $`H-Eu` before
  adding the stock. An actual Right repair move has value at most
  $`H+(E+C(r-1))u`. It is below the translated reference option by
  $`C\ge 2E`.
* The Right move in the stock gives $`H+(Cr-1)u+*`. The same repair
  is at most $`H+(Cr-3)u` by $`C\ge E+3` and hence below that option.

Negating both cuts exchanges the players and gives the lower bound.
Lean packages each pair of residual and drift bounds in
{name}`Xxoxxo.Robust.PathMotif`. The construction
{name}`Xxoxxo.Robust.periodicNetworkModel` verifies closure under surgery
and restriction, the surgery error, and the monochromatic run bound.
{name}`Xxoxxo.Robust.ReferenceModel.graph_edit_stability` combines these
with the graph charge and repair lemmas to apply
{name}`Xxoxxo.Robust.StabilityData.stability`.
[Graph comparison](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/GraphStability.lean)

# Uniform and sublinear errors

At maximum occupied degree $`\Delta`, a radius-$`L` ball has at most
$`(\Delta+1)^L` vertices. Thus $`k` recolorings and $`s` added edges cost
charge at most $`(\Delta+1)^L(k+2s)`. On a fixed finite graph whose edges
are replaced by independently lengthened periodic chains, take each chain
interior and each singleton junction as a reference path. Both the number
of paths and the degree are bounded, and only boundedly many joining
edges are needed. The value stays within a fixed number of ups of
$`\sum_j\lfloor n_j/d_{i_j}\rfloor D_{i_j}`, with one residual per reference
path of length $`n_j` and motif $`i_j`. For fixed motifs, bounded degree,
and $`o(N)` reference paths and edits on $`N` occupied vertices, the same
argument gives an $`o(N)u` error bound in both directions.

```lean
#check Xxoxxo.Robust.network_increment_estimate
#check Xxoxxo.Robust.sublinear_network_error
```

For `xxo` the finite residual checks through length $`33` and the six-cell
shift give $`d=6`, $`D=u`, $`M=4`, and $`c=1`. Use $`E=13`, $`C=30`, and
$`L=5`. A radius-five ball on a path has at most eleven vertices, so $`k`
recolorings cost at most $`330ku`. In particular a sublinear number of
recolorings preserves the leading rate and gives eventual positivity.

*Corollary.* For arbitrary fixed words $`A,B` and $`m=|A|+|B|`, the value
of $`A(\mathtt{xxo})^tB` differs from $`\lceil t/2\rceil u` by at most
$`(330m+\lceil m/6\rceil+5)u` in either direction.

_Proof._ Choose the reference phase to agree throughout the repeated core.
At most $`m` colors change. The clean reference has length $`3t+m` and is
within $`4u` of $`\lfloor(3t+m)/6\rfloor u`. The two integer coefficients
$`\lfloor(3t+m)/6\rfloor` and $`\lceil t/2\rceil` differ by at most
$`\lceil m/6\rceil+1`. Combining the three bounds gives the claim.

```lean
#check Xxoxxo.Robust.decorated_xxo_bound
```

# Rates at a fixed color density

Both `xxo` and `xxxxoo` have black density $`2/3`. The
{ref "affine-values"}[even-run result] gives value zero on every whole-block
`xxxxoo` path. For $`N=6m>0` and $`0\le\lambda\le1` put
$`j=\lfloor\lambda m\rfloor` and join $`2j` copies of `xxo` to $`m-j` copies
of `xxxxoo`. The two reference values sum to $`ju`. Joining them adds at
most one edge.

The six-cell zero shift for `xxxxoo`, starting at length $`43`, reduces
every endpoint value to a board of length at most $`48`. Thus $`M=144`
suffices by the graph birthday bound and its drift is zero. The mixed
estimate uses $`p=6`, $`E=432`, and $`C=864`. The added edge charges at
most $`34` vertices, as each radius-eight ball has size at most $`17`.
Consequently the joined word has black density exactly $`2/3` and lies
within $`29376u` of $`\lfloor\lambda N/6\rfloor u`. The bound is uniform in
$`\lambda` and $`m`.

```lean
#check Xxoxxo.Robust.mixed_motifs_fraction
```

The condition that each motif contains both colors is essential. Flipping
the last stone of an all-black path of length $`n\ge2` changes value zero
to $`(n-2)u+((n-1)\bmod2)*`. The
{ref "no-affine-tail"}[end-stone calculation] also gives an example where a
path has no eventual additive period.

# The order-unit seminorm

For natural numbers $`m,n` with $`n>0`, the ratio $`m/n` is a witness for
$`V` when $`-mu\le nV\le mu`. Define

$$`\lVert V\rVert_u=\inf\{\,m/n\mid n>0,\ -mu\le nV\le mu\,\}.`

To add witnesses $`m_1/n_1` and $`m_2/n_2` for two games, scale by the
opposite denominators and add the inequalities. Their sum has a witness
with denominator $`n_1n_2` and numerator $`m_1n_2+m_2n_1`. Taking the infima
gives the triangle inequality. The result is invariant under negation and
homogeneous under natural multiplication. The birthday bound gives a
finite seminorm for every short dicot. The infimum is taken in the extended
nonnegative reals, where an empty witness set gives infinity. Thus the
seminorm of $`1` is infinite, since every finite stock of ups lies below
$`1`. The seminorm of up is one and that of star is zero, since two stars cancel.

The graph stability theorem gives a witness at denominator one, yielding
$`\lVert G-H\rVert_u\le Cr`.

```lean
#check Xxoxxo.Robust.upSeminorm_add_le
#check Xxoxxo.Robust.Within.upSeminorm_sub_le
```

On some branching graphs, structural invariants yield
{ref "branching-graphs"}[exact values] in place of an error bound.
