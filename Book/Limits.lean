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

#doc (Manual) "Effective stabilization of translated cuts" =>
%%%
tag := "outcome-limits"
file := "What-a-translated-cut-approaches"
%%%

For short cut options $`L,R` and an increment $`D`, set
$`Q_n=\{L+nD\mid R+nD\}` and $`B_n=Q_n-nD`. To compare $`B_n` with a fixed short
anchor $`A`, write $`o(B_n-A)` for the pair of Left's winning bits, with
Left and Right to move respectively. For any game $`G`, these bits test
$`G\nleq 0` and $`0\le G`. Thus $`A+nD\le Q_n` is the second bit, and
$`Q_n\le A+nD` is the complement of the first. The complete test below
replaces the chosen strategy cutoffs of {ref "bounded-strategies"}[bounded strategies]
by bounds derived from finite presentations.

*Theorem (finite-torsion stabilization).* Suppose $`D\ge0` and the options of
its chosen presentation lie in a finite subgroup $`T` of game values. Suppose
every element of $`T` has a short presentation all of whose followers have
values in $`T`. Let $`f` count the followers of the chosen form of $`-A`,
including the form itself, and let $`q` count the distinct follower forms of
the cut options, including those options. Then

$$` o(B_n-A)=o(B_N-A)\quad(n\ge N),\qquad N=2|T|f(q+1). `

The count distinguishes forms even when their values are equal. Each universal
order comparison, and hence equality, is tested by evaluating the flags for
$`0\le n\le N`.

# The pure-stock row

For each $`\gamma\in T`, choose among the follower-closed presentations of
$`\gamma` one of least rank, where rank is the number of proper subpositions.
If a move leads to value $`\delta`, its resulting form has smaller rank and
is itself eligible as a representative of $`\delta`. The chosen representative
of $`\delta` has rank no larger. Moves between the chosen representatives
therefore decrease rank. This construction is
{name}`Xxoxxo.Robust.torsionArena`.

Let $`H` consist of pairs $`(q',F)`, where $`q'` is an option follower and
$`F` is a follower of $`-A`. The pure-stock row $`P_j` records both flags of

$$` q'+F+jD+\gamma,\qquad (q',F)\in H,\quad \gamma\in T. `

Moves in the ordinary forms or in the torsion representative read smaller
entries in the same row. A stock move replaces one $`D` by an option
$`a\in T`, so it reads the preceding row at $`\gamma+a`. There is no such
move at $`j=0`. A Left turn is a disjunction of the resulting flags and a
Right turn is a conjunction. The deterministic recurrence uses only the
preceding row and the ordinary move lists.

Both bits are monotone in the game order. Since adding $`D\ge0` increases
a game, each coordinate can turn from false to true only once. A repeated
row stays fixed under the deterministic update. The pure-stock row has
width $`c=2|T|fq`, so $`P_j=P_c` for $`j\ge c`.

# The comparison row

Fix the translation parameter $`n`. At the second row index $`j`, record
the outcomes of $`Q_n+F-jD+\gamma`, with $`F` a follower of $`-A`.
A move in the cut to $`q_0+nD` leaves

$$` q_0+F+(n-j)D+\gamma. `

Its flag can be read from $`P_{n-j}`. Moves in $`F` or $`\gamma` still read
smaller entries of the same row. A move in a copy of $`-D` reads the
preceding row at the torsion value obtained by adding the option of $`-D`.
The last row at $`j=n`, read at $`F=-A` and $`\gamma=0`, gives the two
flags in the theorem.

```lean
open Xxoxxo.Affine Xxoxxo.Robust in
example {F H Γ : Type} (X : TranslationRows F H Γ)
    (n : ℕ) (f : F) (γ : Γ) (p : Player) :
    let shift := n • X.increment.value
    X.computed n f γ p = leftFlag p
      ((X.cut.translate shift).value + X.followers.value f +
        X.torsion.value γ - shift) :=
  X.computed_correct n f γ p
```

For $`n\ge c`, row zero uses the fixed input $`P_c`. The same update
applies through row $`n-c`, since all these rows use the fixed pure input.
This common initial calculation can be continued as far as desired by
choosing $`n` large enough. Its bits are nonincreasing along each such
prefix, because adding $`-D` decreases the comparison game. After at most
its width $`w=2|T|f`, a repeated row freezes the update. When $`n\ge c+w`,
the remaining $`c` inputs are always $`P_{c-1},\ldots,P_0` and are applied
to the same row. The last row is therefore constant at and above $`c+w`.

{name}`Xxoxxo.Robust.short_torsion_translation_stable_from_cutoff` expresses the
widths as two product cardinalities. On explicit finite move tables,
{name}`Xxoxxo.Robust.TranslationRows.testLower_iff`,
{name}`Xxoxxo.Robust.TranslationRows.testUpper_iff`, and
{name}`Xxoxxo.Robust.TranslationRows.testEquality_iff` verify the finite Boolean
tests. The adapter from arbitrary short forms uses classical choice to
enumerate their finite move sets.

For $`D=u`, the two values $`0,*` suffice for $`T`. More generally
$`D=\{0\mid *m\}` is positive for every nonzero finite nimber $`*m`. Left's
option zero makes it a win for Left moving first, and its sole Right option
$`*m` is a win for Left moving next. The nimbers below a power of two
containing $`m` are closed under taking options and under exclusive-or.
{name}`Xxoxxo.Robust.short_nimber_translation_stable` proves the specialization.

*Without the sign hypothesis*, the flags are eventually periodic. Store
$`P_n` together with a function on comparison rows: the composition of the
updates for $`P_{n-1},\ldots,P_0` in that order. At the next step, prepend
the update for $`P_n` and advance the pure row. Both components have finite
state spaces, and the final flag is a function of this pair. A repeated
pair makes its orbit periodic. This is the finite-state argument in
{name}`Xxoxxo.Robust.TranslationRows.computed_eventually_periodic`.

# Several increments

*Signed up coefficients.* Suppose $`K_i=k_i u+\eta_i` with $`k_i\in\mathbb Z`
and $`\eta_i` finite nimbers. A count vector $`\mathbf m` gives
$`S=zu+\eta`, where $`z=\sum_i m_i k_i` and $`\eta` depends only on
$`\mathbf m\bmod 2`. Fix the parities and absorb $`\eta` into the cut
options and anchor. The comparison flags are constant on the positive tail
of $`z` by stabilization with increment $`u`. To obtain a negative tail,
negate all the games and exchange the Left and Right option lists. Swapping
the players takes a pair of Left-winning bits $`(b_L,b_R)` to
$`(\neg b_R,\neg b_L)`. Taking the largest of the finitely many cutoffs
leaves only the parity vector and the signed weight clipped at that common
bound. The clipping identity is {name}`Xxoxxo.Robust.signed_flags_clip`.

If the admissible counts form a semilinear set, test each linear piece
$`a+\sum_j c_jv_j` with $`c_j\in\mathbb N`. Read padded binary expansions
of all $`c_j` together, most significant digit first. Write $`z_0` for the
base weight and $`w_j` for the weight of generator $`v_j`. Let $`b` be the
common cutoff for the final signed weight. Use the larger internal bound
$$` K=b+|z_0|+\sum_j|w_j|. `
The partial weight $`z'` changes to $`2z'+\delta`, where a digit vector
contributes a sum $`\delta` of a subset of the $`w_j`. Since $`|\delta|\le K`,
even the largest opposing digit sends $`z'\ge K` to at least $`K`, and
$`z'\le -K` to at most $`-K`. Clipping therefore commutes with the update.
Adding the base weight to either boundary still puts the result at or
beyond the corresponding final cutoff $`\pm b`. The last digit vector
determines the coefficient parities and hence the
count parities after adding the base. Reachability in this finite machine
tests all vectors in the piece. The implementation searches only reachable
states and its correctness proof removes loops from words witnessing
reachability. {name}`Xxoxxo.Robust.testSignedSemilinear_iff` proves this arithmetic test,
and {name}`Xxoxxo.Robust.signed_nimber_semilinear_comparison` connects it to game comparison.

*Independent positive stocks with dicot data.* A position is dicot if at
every follower both players have a move or both have none. Suppose the
anchor and cut options have dicot presentations, $`L\ne\varnothing`, and
each $`D_i>0` has a short presentation with only nimber-valued options.
These option values are finite nimbers: the birthday of each value is at
most the finite birthday of its chosen form, and a nimber's birthday is
its heap size. Let $`b` bound the birthdays of $`q_0+F`, for each cut option $`q_0` and
follower $`F` of $`-A`. Then both comparison flags are preserved by
clipping each count at $`b+2`.

The estimate is that $`(b+2)D+G+N>0` for such a $`D>0`, a dicot
$`G` of birthday at most $`b`, and any nimber $`N`. Positivity of $`D`
forces a Left option of value zero: some Left option must be nonnegative,
and the only nonnegative nimber is zero. If the chosen form of $`G` is
terminal, Left moving first can remove a nonzero nimber or play to zero
in a copy of $`D`. With two copies, a Right opening leaves at least one copy
and a nimber, to which the first-player argument applies. If the chosen
form is nonterminal,
any move in it lowers birthday. Left can use such a move immediately,
or reply there after a Right opening in the nimber or in one stock.
In the latter case at least $`b+1` copies remain, enough for the smaller
birthday. A Right opening in $`G` already lowers the birthday.
{name}`Xxoxxo.Robust.dicot_nimber_stock_pos` proves this estimate.

Clip one coordinate at a time. Include all other negative stocks in the
ordinary follower component. In a cut exit, an untouched copy of another
stock cancels its contribution to the shift. A touched copy contributes a
nimber follower plus its positive increment, after replacing the originally
chosen nimber-valued options by nim heaps. The residual from the other
stocks thus lies above a single nimber. Once the distinguished coordinate
has been touched $`b+2` times, the birthday estimate makes every cut exit
positive, so Left wins under either opening convention. Before that point,
a fresh distinguished copy is available for every stock size at least
$`b+2`. Matching moves proves clipping, and repeating for every coordinate
reduces the universal test to $`\{0,\ldots,b+2\}^I`.
{name}`Xxoxxo.Robust.exists_exit_birthday_bound` supplies a common $`b`, and
{name}`Xxoxxo.Robust.dicot_vector_finite_tests` gives the finite-cube equivalence.

# Limits in two enlargements of the game group

Embed a short value $`G` in a product of discrete two-bit spaces by recording
$`o(G-A)` for every short probe $`A`. This map is injective because the
coordinate at $`A=G` reads the second-player win exactly for $`G`.
Take the closure of the image. Translating by a fixed short value $`H`
reindexes the probes by $`A\mapsto A-H`. Negation uses $`A\mapsto -A` and
complements the exchanged bits. These operations are continuous and preserve
the closure. Coordinatewise stabilization of $`B_n` gives a limit there.
If the limit is the profile of a short game $`A`, the probe at $`A` is
eventually the second-player win, so $`B_n=A` eventually.

For $`J_n=\{nu\mid nu,nu+*\}`, put $`V_n=J_n-nu`. The strict comparison
in {ref "bounded-strategies"}[the bounded-stock example] makes $`V_n` strictly
increasing, and the theorem with increment $`u` fixes each probe eventually.
Its limit has no short representative, as expressed by
{name}`Xxoxxo.Robust.exists_nonshort_profile`. The pairs $`(V_n,-V_n)` and
$`(V_{n+1},-V_n)` approach the same pair of profiles. The first sum is zero
and the second is strictly positive throughout. Their zero probes differ,
so joint addition cannot extend continuously to this closure.

```lean
open Xxoxxo Xxoxxo.Robust in
example :
    ¬ ∃ add : ProfileCompletion × ProfileCompletion →
        ProfileCompletion,
      Continuous add ∧ ∀ g h,
        add (toProfile g, toProfile h) =
          toProfile (g + h) :=
  no_continuous_add
```

An enlargement that retains addition uses all lower sets of short values.
Embed $`G` as $`\downarrow G` and add lower sets by taking all sums of
their members. This is again a lower set, since $`z\le x+y` implies
$`z=(z-y)+y` with $`z-y\le x`. The sum is associative and commutative,
has identity $`\downarrow0`, and distributes over joins given by unions.
The supremum $`\bigcup_n\downarrow V_n` has no greatest element because
$`V_n` increases strictly. A lower set $`I` is invertible precisely if
it is principal. If $`I+J=\downarrow0`, choose $`x\in I,y\in J` with
$`x+y=0`. Then every $`x'\in I` satisfies $`x'+y\le0`, hence $`x'\le x`.
Conversely $`\downarrow(-x)` inverts $`\downarrow x`.
{name}`Xxoxxo.Robust.lowerSet_invertible_iff` formalizes this characterization.

The {ref "four-touches"}[four-touch argument] applies positivity of cut exits to the $`\mathtt{xxo}`
reference boards. For those cuts, four used copies suffice, yielding a much
smaller finite test than the general row widths.
