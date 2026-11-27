/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Affine.Comparison

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Affine comparison from finite references" =>
%%%
tag := "affine-comparison"
file := "What-a-finite-certificate-must-prove"
%%%

Let $`Q=\{L\mid R\}` be a finite cut of short game values. For a game $`S`, write

$$` Q(S)=\{l+S:l\in L\mid r+S:r\in R\}. `

The cut $`Q(S)` has the options obtained by moving in the $`Q` component of the disjunctive
sum $`Q+S`. The sum also has moves in $`S`. An affine comparison needs to account for those
moves before an equality of option sets can yield an equality of game values.

# Domination of increment moves

*Lemma (translation by a sum).* Let $`S` be a sum of copies of finitely many presented
games $`K`. Suppose every Left option $`a` of each $`K` has a witness $`l\in L` with

$$` Q+a\le l+K. `

Then $`Q+S\le Q(S)`. Dually, if each Right option $`a` has a witness $`r\in R` with
$`r+K\le Q+a`, then $`Q(S)\le Q+S`. Both families of witnesses together give equality.

A Left move in a particular copy of $`K` leaves $`Q+a+(S-K)`. Adding $`S-K` to the
witness inequality shows that $`l+S` is at least as good for Left. This is a move in the
cut component and remains available regardless of the other copies. Every Right move in
$`Q(S)` is already a Right move in $`Q+S`. The two premises of cut monotonicity from
{ref "play"}[Conway comparison] now give $`Q+S\le Q(S)`. Negating the games exchanges
Left and Right and reverses the order, giving the dual statement. The proof uses the
chosen option lists for the increments and works for positive, negative, and fuzzy increments.

The Lean lemma takes the actual list of copies. Membership in that list is enough to
reuse the witness for a given presentation at each occurrence.

```lean
open Xxoxxo.Affine in
example (Q : Cut) (copies : List Cut)
    (witness : ∀ K ∈ copies, Q.LowerWitness K) :
    Q.value + Cut.total copies ≤
      (Q.translate (Cut.total copies)).value :=
  Q.value_add_le_translate copies witness
```

# A finite affine comparison theorem

Let $`x` range over states with a well-founded relation on followers. There are finitely
many moves at each state. Each move specifies a finite list of smaller states
$`y_1,\ldots,y_k` and a fixed game $`h`. Its value under an assignment $`V` is
$`h+\sum_j V_{y_j}`. Use $`G` for the actual values and $`C` for a proposal. Denote by
$`Q_x` the cut obtained by evaluating the legal moves at $`x` with $`C`. Evaluating the
same moves with $`G` gives a cut of value $`G_x`.

*Theorem (affine lower bound).* Choose finite sets of exceptions and references, and a
finite list of increment presentations at each reference. For every nonexceptional state
$`x`, suppose some reference $`b` and some sum $`S` of its increments satisfy

$$` C_x=C_b+S,\qquad L_x=L_b+S,\qquad R_x=R_b+S. `

Here $`L_x,R_x` are the options of $`Q_x`, and option equality concerns membership,
allowing repeated values in the lists. The following finite tests imply $`C_x\le G_x`
for all states.

1. Check $`C_x\le G_x` at each exception.
2. Check $`C_b\le Q_b` at each reference.
3. Check a Left witness $`Q_b+a\le l+K` for every Left option of every increment at that reference.

For a nonexceptional state, the reference check and the translation lemma give
$`C_x=C_b+S\le Q_b+S\le Q_b(S)=Q_x`. By induction, each proposed follower value is at
most its actual value. Addition preserves these inequalities, including the fixed game
in each move. Thus the proposed value of each move is at most the value of that same
move in the actual game. The Left and Right premises of cut monotonicity both follow,
giving $`Q_x\le G_x`.

In Lean the comparison of cuts is a separate step. The hypothesis `smaller` contains
exactly the comparisons supplied by well-founded induction.

```lean
open Xxoxxo.Affine in
example {α : Type} (M : MoveSystem α) (x : α)
    (C G : α → Game.{0})
    (smaller : ∀ y, M.smaller y x → C y ≤ G y) :
    (M.cut C x).value ≤ (M.cut G x).value :=
  M.cut_value_mono x smaller
```

The theorem {name}`Xxoxxo.Affine.lower` uses a {name}`Xxoxxo.Affine.ReferenceCover` for
the choices of reference, copies, and translated option sets. For the upper bound,
reverse the comparisons at the exceptions and references, and use Right witnesses.
{name}`Xxoxxo.Affine.upper` permits a separate proposal and reference cover. Proving
both bounds for one proposal yields {name}`Xxoxxo.Affine.exact_value`.

The local witnesses prove a uniform comparison for every number of copies. The
{ref "bounded-strategies"}[bounded-strategy argument] keeps the same comparison
of cuts and allows replies that use several moves before opening the cut.
