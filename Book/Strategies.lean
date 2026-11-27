/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Decorated.DirectShort
import Xxoxxo.Decorated.StockStrategies
import Xxoxxo.Decorated.Induction
import Xxoxxo.Decorated.StockExample
import Xxoxxo.Decorated.Strict

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Comparison by bounded strategies" =>
%%%
tag := "bounded-strategies"
file := "Winning-with-a-bounded-stock"
%%%

Fix short games $`A,K_1,\ldots,K_d` with chosen presentations and a finite cut
$`Q=\{L\mid R\}`. For $`\mathbf m\in\mathbb N^d`, set $`S=\sum_i m_iK_i`. To prove
$`A+S\le Q(S)`, it suffices to show that Left wins with Right to move in

$$` Q(S)-A-\sum_i m_iK_i. `

The {ref "affine-comparison"}[domination lemma] answers a move in an increment by
settling the cut immediately. The comparison game allows a strategy to postpone settlement.

# Cancellation at the first cut move

Keep the cut intact until either player chooses one of its options. The other playable
components are a follower $`F` of $`-A` and $`m_i` separate copies of $`-K_i` for each
$`i`. Call a copy used once it has received its first move, even if its current follower
$`H` is zero. A cut move to $`q+S` cancels the contributions of all untouched copies,
leaving

$$` q+F+\sum_{\text{used copies }(i,H)}(K_i+H) `

with the other player to move. The added $`K_i` for a used copy must remain in this
formula even when $`H=0`. In Lean, {name}`Xxoxxo.Decorated.Slot` distinguishes those
followers from fresh copies, and {name}`Xxoxxo.Decorated.StockGame.mem_actual_options`
matches their moves with moves in the full comparison game.

*Theorem (bounded strategies).* Fix a positive integer $`B_i` for each stock. For each
coordinate, test its exact sizes $`0,\ldots,B_i-1` and one class for all sizes at
least $`B_i`. Represent this last class by $`B_i` copies. If its last fresh copy
is touched before settlement, declare a loss for the player whose win is being tested.
At settlement use the residual game above. A live position with no moves follows
the normal-play rule. If Left wins every test with Right opening, then $`A+S\le Q(S)` for
all multiplicities. To prove $`Q(S)\le A+S`, test for a Right win with Left opening and
make the stock-limit event a loss for Right.

To transport a successful strategy, fix an actual stock vector. In each large class
every live position still has a fresh representative. Every extra fresh copy has the
same moves as that representative. A move in a used copy or in $`F` is matched
directly. The residual after settlement agrees for the finite model and the actual
game, as the extra copies were untouched. Recursion on the strategy therefore gives a
winning choice on the designated player's turn and a winning continuation against every
reply on the opponent's turn.

The sum of the current component ranks decreases by at least one on every
nonsettling move. The initial sum plus one is enough depth to include a final
settlement or a position with no moves. In the Boolean test, a winning choice is an
`any` over the moves and a win against every reply is an `all`.
{name}`Xxoxxo.Decorated.StockGame.checkPasses_iff` identifies this Boolean recursion
with {name}`Xxoxxo.Decorated.StockGame.Passes` when the settlement outcomes are exact.
{name}`Xxoxxo.Decorated.StockGame.passes_exact_stock_iff` gives equivalence with actual
play for exact stocks. For the class at the cutoff, the declared loss makes the check
a sufficient condition for a uniform comparison.

{name}`Xxoxxo.Decorated.StockGame.comparison_of_finite_tests` uses that rank bound.
{name}`Xxoxxo.Decorated.short_game_comparison_of_finite_tests` applies it to short
Conway presentations by enumerating each finite move set and ranking a form by the
number of its proper subpositions.

# Direct witnesses and delayed replies

Choose the untranslated cut itself as the presentation of the anchor
$`A=Q(0)`, and choose its negation as the anchor component.
{name}`Xxoxxo.Decorated.shortFormOfCut` constructs this presentation from the
short option forms. Use the negated increment presentations for the other
components. An opening in either the cut or the anchor can then be mirrored
in the other. An opening to
$`-a` in a fresh copy of $`-K_i` can be answered by a cut move to $`l+S`,
leaving $`l+K_i-A-a\ge0` with Right to move. This is precisely the Left
witness inequality. There is a dual Right strategy. Only one copy has been
touched before settlement, so $`B_i=2` suffices.
{name}`Xxoxxo.Decorated.StockGame.passes_of_direct_witness` constructs these replies.
For a lower bound with $`A\le Q(0)`, the comparison with $`Q(0)+S` gives the
one with $`A+S` by transitivity.

*Example.* Let $`K=u=\{0\mid *\}` and $`A=\{2u+*\mid *,u\}`. A direct Right
witness for the option $`*` of $`u` would have to satisfy $`r+u\le A+*` for
$`r= *` or $`r=u`. Neither does. For the first choice, adding $`*` would give
$`u\le A`, blocked by the Right option $`u` of $`A`. The second choice
would require $`2u\le A+*`, blocked by the Right option $`*+*=0`
of $`A+*`. The finite test with cutoff three passes for both orders. Its
seven-position arena evaluates settlements
by comparing integer multiples of $`u` with $`0,* ,A,A+*`. The certified threshold
comparisons reduce these tests to integer inequalities, and Boolean evaluation checks
the four stock classes for each designated winner. Consequently the shift identity
holds at every multiple of $`u`.

```lean
open Xxoxxo Xxoxxo.Affine Xxoxxo.Decorated in
example (m : ℕ) :
    (¬ (Cut.mk [2 • up + star] [star, up]).UpperWitness
      ⟨[0], [star]⟩) ∧
    gameFromOptions [2 • up + star + m • up]
        [star + m • up, up + m • up] =
      stockAnchor + m • up :=
  ⟨stock_no_direct_right_witness,
    stock_translation_identity m⟩
```

# Exact option shifts can give strict value inequalities

For $`J_n=\{nu\mid nu,nu+*\}`, the options translate exactly by $`u`, yet

$$` J_n+u<J_{n+1}\qquad(n\ge0). `

First $`nu\le J_{n+1}` by Conway comparison. Its Right options are $`(n+1)u`
and $`(n+1)u+*`, neither of which is below or equal to $`nu`. For the second
comparison, Left can move in the star of $`u+*` to the positive game $`u`.
For $`n>0`, the Left option $`(n-1)u` of $`nu` cannot be at least
$`J_{n+1}`, which has a Left option $`(n+1)u`. The case $`n=0` has no
Left option to check.

Both $`J_n` and $`nu+*` have a Right option $`nu`, so $`J_{n+1}` is at most
neither of them. These are the two Left options of $`J_n+*`. Its Right options
include $`nu` and $`nu+*`, which are at most the corresponding Right options of
$`J_{n+1}`. This proves $`J_n+*\le J_{n+1}`. In $`J_n+u`, the extra
Left option $`J_n` therefore gives no obstruction to $`J_n+u\le J_{n+1}`.
The extra Right option $`J_n+*` obstructs the reverse comparison.

```lean
open Xxoxxo Xxoxxo.Decorated in
example (n : ℕ) :
    (jCut n).translate up = jCut (n + 1) ∧
    jValue n + up < jValue (n + 1) :=
  ⟨jCut_translate n, jValue_add_up_lt_succ n⟩
```

# Use a strategy as an inductive comparison

For recursive families with proposal $`C_x` and proposed cut $`Q_x`, choose a
reference for each nonexceptional state. Its data are an anchor $`A`, a cut $`Q`,
and a list of allowed increments. For the chosen shift $`S`, prove

$$` C_x\le A+S\le Q(S)\le Q_x. `

The bounded test supplies the middle inequality uniformly. The outer inequalities
can follow from domination, even when literal option-set equality is unavailable.
The induction from {ref "affine-comparison"}[affine comparison] then gives $`Q_x\le G_x`
from the smaller states. Check the exceptions directly.
{name}`Xxoxxo.Decorated.comparison_of_references` applies the same argument in either
direction, allowing independent reference data for the two bounds.

A bounded-strategy test starts with cutoffs chosen by the prover. The {ref "outcome-limits"}[row computation] gives
a cutoff computed from the presentations under a finite-torsion hypothesis. It also
uses the strict example to distinguish stabilization of outcomes from stabilization
of values.
