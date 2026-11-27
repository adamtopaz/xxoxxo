/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.ProfileLimits
import Xxoxxo.Robust.Signed
import Xxoxxo.Robust.VectorClipping
import Xxoxxo.Robust.TorsionSubgroup

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What a translated cut approaches" =>
%%%
tag := "outcome-limits"
%%%

Consider a fixed pair of option lists and a positive game $`D`. Translate every
option by $`nD`, evaluate the resulting cut $`Q_n`, and subtract $`nD` from
its value. Call the result $`B_n`. Even when these residual values keep changing,
we can ask a sharper question. For a fixed opponent $`A`, do the winners of
$`B_n-A` eventually stop changing?

# Compute a row for the untouched stock

Assume every option of $`D` belongs to a finite subgroup $`T` with chosen
presentations whose followers stay in that subgroup. Keep two bits, Left's wins
going first and second, for each game $`F+jD+\gamma`. Here $`F` is a follower
of a fixed form and $`\gamma\in T`. At $`j>0` a stock move reads a bit from
the preceding row at the new torsion coordinate. Moves in $`F` and $`\gamma`
read entries in the present row at a smaller rank. With Left to play, combine
the options by disjunction. With Right to play, use conjunction.

The row update is deterministic. Adding a nonnegative $`D` can only increase
each Left winning bit. Each strict change uses up a previously false bit, so a
row of width $`w` becomes fixed after at most $`w` changes. A repeated row cannot
start changing again because it has exactly the same successor.

How do we choose ranks when distinct presentations have the same value? For
each $`\gamma\in T`, choose a follower-closed presentation of least rank, where
rank counts distinct proper subpositions. Each option has lower rank and is
itself a candidate presentation for its value. Replacing it by the chosen
presentation for that value can only lower the rank further. This makes
moves within $`T` well founded even after identifying equal game values.
{name}`Xxoxxo.Robust.torsionArena` carries out that choice.

# Compute the diagonal

Fix $`n` and build a second table. At row $`j` its entries are the outcomes of
$`Q_n+F-jD+\gamma` for followers of $`-A`. Opening the cut to $`q+nD` now exits
to $`q+F+(n-j)D+\gamma`. Those are entries in the first table, with the fixed
forms chosen to include all required exits. A move in a down-stock copy reads
the preceding row of the second table.

For $`n` large, the first several rows all receive the same stabilized exit
input. Their entries can only decrease, since the second table adds $`-D`.
After a second row width, this part of the calculation is fixed too. The final
exit inputs have offsets $`C-1,C-2,\ldots,0` and are identical for every $`n`.
The last row, where $`j=n`, therefore stabilizes. This proves a finite test for
both inequalities against $`A`, including equality when both hold.

{name}`Xxoxxo.Robust.TranslationRows.computed_correct` connects the Boolean
calculation to the actual game. {name}`Xxoxxo.Robust.TranslationRows.computed_stable`
uses the sum of the two row widths as a cutoff. With explicit finite tables,
the computation enumerates the rows. For general short forms the Lean adapter
uses classical choice to enumerate their finite move sets. The short-form constructor
builds the follower sets for an arbitrary anchor and finite option lists.
{name}`Xxoxxo.Robust.short_nimber_translation_stable` treats the entire family
$`D=\{0\mid *m\}` for nonzero finite $`m`. Nimbers below a sufficiently large
power of two are closed under both moves and exclusive-or.

Without positivity the bits can cycle. There is still a finite autonomous
calculation. Store the current pure-stock row together with the composed
function that applies all the remaining cut updates. Advancing $`n` extends
this function by one transition. The pair has only finitely many possible
values, so its orbit eventually repeats. The resulting game outcomes inherit
the period. [Finite-state proof](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Stabilization.lean) · [Short-game entry points](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/ShortTranslation.lean)

# Several increments with different signs

Consider increments $`k_i u+\eta_i`, where $`k_i` is an integer and
$`\eta_i` is a finite nimber. A count vector $`m` gives a single up coefficient
$`z=\sum_i m_i k_i`. Each nimber added to itself is zero, so the remaining
nimber depends only on the parities of the counts. For each parity vector,
absorb its nimber into the cut options and anchor. The positive tail in $`z`
stabilizes by the row theorem. To handle the negative tail, conjugate all
games, exchanging the Left and Right option lists and starting-player flags.
Taking the largest cutoff over the finitely many parity vectors leaves two
constant tails and a finite middle. {name}`Xxoxxo.Robust.signed_flags_clip`
states the resulting clipping identity.

A semilinear set of admissible counts is a finite union of sets of the form
$`a+\sum_j c_j v_j` with $`c_j\ge0`. Which clipped weights and parities occur
in one such set? Read the binary digits of all $`c_j` together, most significant
first. Each digit doubles the partial weight and adds a bounded signed sum.
Beyond a threshold covering all one-digit contributions and the base weight,
no continuation can bring the weight back into the finite middle. The
machine can remember just the side of that threshold, the exact middle
weights, and the latest parity bits. Every coefficient vector has a padded
binary expansion, so exploring its reachable states tests the whole piece.
{name}`Xxoxxo.Robust.testSignedSemilinear_iff` proves the arithmetic decision
procedure, and {name}`Xxoxxo.Robust.signed_nimber_semilinear_comparison`
connects its Boolean answer to both game outcomes.

# Independent positive stocks with dicot data

A game is _dicot_ if at every follower either both players have a move or
neither does. Now let $`A,L,R` have dicot presentations, with a Left option
available in the cut. Suppose each positive increment $`D_i` has only nimbers
as options. Let $`b` bound the birthdays of all $`q+F`, where $`q` is a cut
option and $`F` is a follower of $`-A`. A stock of $`b+2` copies of any
one increment makes such an exit positive, even in the presence of another
nimber. The other untouched increments can only increase it.

For the birthday estimate, first consider a terminal dicot. A positive
increment of the indicated kind has zero as a Left option. With a nimber
and at least one copy, Left wins moving first by removing the nonzero
nimber or opening a copy. With two copies Left can also answer any opening
by Right. At a nonterminal dicot, Left can play there to lower its birthday.
A Right move there lowers it as well. If Right opens a stock copy or the
nimber, Left replies in the dicot, while the remaining stock still meets
the smaller birthday bound. {name}`Xxoxxo.Robust.dicot_nimber_stock_pos`
proves the estimate by induction.

Clip one coordinate at a time. Keep the other stocks in a follower arena,
so their individual legal moves remain available. Their residual contribution
has a nimber lower bound, enough for the birthday estimate to make every cut
exit positive once the distinguished stock has been touched sufficiently
often. At that point Left can open the cut immediately. Before reaching it,
an untouched distinguished copy on either side can match a move on the
other side. This identifies the two starting-player flags before and after
clipping, and induction over the coordinates proves the cube bound. A
universal comparison thus reduces to the cube $`\{0,\ldots,b+2\}^I`.
{name}`Xxoxxo.Robust.exists_exit_birthday_bound` supplies the common birthday
bound, and {name}`Xxoxxo.Robust.dicot_vector_finite_tests` applies the cube
test to any predicate of the two flags.

# Two completions and what they preserve

Use every short game $`A` as a probe. A value $`G` determines a point in the
product of four-element outcome spaces by recording $`o(G-A)` at each probe.
The coordinate at $`G` distinguishes $`G` from every other short game. The
closure of the image contains limits of sequences with eventually constant
coordinates. Translation by $`H` replaces the probe $`A` by $`A-H`. Negation
replaces it by $`-A` and exchanges the winning flags of the two players.
Both operations extend continuously. If a sequence tends to the profile of
a short game $`A`, the probe at $`A` eventually reports a second-player win.
That forces the sequence itself to equal $`A` eventually.

Take $`J_n=\{nu\mid nu,nu+*\}`. The strict comparison
$`J_n+u<J_{n+1}` from the {ref "bounded-strategies"}[stock chapter] makes
$`V_n=J_n-nu` strictly increasing. Its probes stabilize by the theorem above.
The limit therefore has no short representative.
{name}`Xxoxxo.Robust.exists_nonshort_profile` proves both assertions together.

There is a price for retaining every probe. The pairs $`(V_n,-V_n)` and
$`(V_{n+1},-V_n)` have the same limit. Adding the first pair always gives
zero. Adding the second always gives a strictly positive game. Already at the
zero probe these outcomes differ, ruling out a jointly continuous extension
of addition. {name}`Xxoxxo.Robust.no_continuous_add` quantifies over all
proposed extensions.

Instead, one can embed $`G` as its principal lower set $`\downarrow G`. Add
lower sets by taking all sums of their members. This set is downward closed.
If $`z\le x+y`, then $`z-y\le x` and $`z=(z-y)+y`. Unions give arbitrary
joins, and addition distributes over unions. The increasing sequence above
has supremum $`\bigcup_n\downarrow V_n`, with no greatest element. An
invertible lower set must have a greatest element. Indeed, if $`I+J=\downarrow0`,
choose $`x\in I,y\in J` with $`x+y=0`. Every $`x'\in I` satisfies
$`x'+y\le0`, hence $`x'\le x`. Conversely the inverse of $`\downarrow x`
is $`\downarrow(-x)`. [Lower-set proofs](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Ideals.lean) · [Limit and obstruction](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/ProfileLimits.lean)
