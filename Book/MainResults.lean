/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/

import VersoManual
import Xxoxxo.MainResults
import Xxoxxo.Robust.Original
import Xxoxxo.Robust.XXOStability

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The main theorems" =>
%%%
tag := "main-theorems"
file := "The-main-theorems"
%%%

Throughout, $`V` denotes a normal-play Conway value. On a graph, Black
(Left) and White (Right) take turns moving one of their stones onto an
adjacent opposing stone. The source becomes empty. For games $`G,H`,
the order $`G\le H` means that Left wins moving second in $`H-G`. All
bounds below are in this order, so they also hold after adding an
arbitrary game to both sides. Write $`*=\{0\mid0\}` and $`u=\{0\mid *\}`.

# The value of a repeated word

*Theorem A (the repeated-`xxo` conjecture).* For $`q=\mathtt{xxo}` and every
integer $`t\ge0`, the fully occupied path obtained by concatenating $`t`
copies of $`q` has value

$$` V(q^t)=\left\lfloor\frac{t+1}{2}\right\rfloor u. `

The stronger assertion concerns a path whose interior follows the same
three-letter pattern, starting in any phase, and whose two endpoints have
arbitrary colors. For each of these twelve types and every length
$`n\ge28`, prolonging the interior by six cells increases the value by
$`u`. Two whole copies of $`q` comprise six cells. Hence the values on each
parity class of block counts form an arithmetic progression once the
length cutoff is reached. The exact small cases fix its two intercepts.

For $`t=2s` the coefficient is $`s`, and for $`t=2s+1` it is $`s+1`.
Thus the floor in Theorem A equals $`\lceil t/2\rceil`. Lean expresses
the floor directly by division in $`\mathbb N`. The independently checked
four-touch proof gives, in particular, the odd case.

```lean
open Xxoxxo in
example (s : ℕ) :
    value (repeatXXO (2 * s + 1)) = (s + 1) • up := by
  rw [Robust.xxoxxo_conjecture_four_touch]
  congr 1
  omega
```

Two proofs of the six-cell identity reduce it to finite checks. The
{ref "four-touches"}[four-touch argument] uses path values through length
$`67` to control a comparison at every stock size. The
{ref "lifting"}[two-up argument] uses checks through length $`73` to absorb
moves in two added ups. Both prove equality of values. In particular, the
result determines what the path contributes in a sum with any other position.

# Effective stabilization of translated cuts

*Theorem B.* Let $`L,R` be finite lists of options with short presentations,
and let $`A` be a short game with a chosen presentation. Let $`D\ge0` have a
presentation with finite option sets in a finite subgroup $`T` of game values.
Assume that each element of $`T` has a short presentation all of whose
followers have value in $`T`. Put

$$` Q_n=\{\,L+nD\mid R+nD\,\},\qquad B_n=Q_n-nD. `

Count distinct followers of the chosen presentations, including each root.
Let $`f` be the count for $`-A` and $`q` the count for all the options in
$`L,R` taken together. For every $`n\ge N=2|T|f(q+1)`, the two Left-winning
flags of $`B_n-A` equal those at $`N`. The flags record Left's result when
Left starts and when Right starts. The latter decides $`A+nD\le Q_n`, and
the negation of the former decides $`Q_n\le A+nD`. Thus testing both through
$`N` decides equality for every $`n`.

The cutoff has two summands because the proof evaluates two tables.
One computes outcomes after a player has opened the cut. Its rows have
$`2qf|T|` entries. The other keeps the cut intact while both players
move in the other components. Its rows have $`2f|T|` entries. Positivity in the
weak form $`0\le D` forces the relevant rows to change in only one
direction. {ref "outcome-limits"}[The stabilization proof] shows why the
sum of the two widths bounds the diagonal of the second table.

In the independent Lean statement, the cutoff depends only on these
finite index sets. `Followers` counts game forms, so distinct forms of
the same value may contribute separate entries.

```lean
open Xxoxxo.MainStatements in
example (A : ShortForm) (L R : List ShortForm)
    (T : AddSubgroup Game.{0}) :
    translationCutoff A L R T =
      Nat.card ((Followers (L ++ R) ×
        Followers [negative A]) × T × Player) +
      Nat.card (Followers [negative A] × T × Player) := rfl
```

# Stability under edits to a periodic network

*Theorem C.* Consider a disjoint union of occupied paths. Each path has a
periodic interior of type $`i`, with a motif containing both colors and
having length at most $`p`. The end colors are free. Suppose that for every
phase, choice of endpoints and length $`n`, the clean path value $`H_i(n)`
satisfies

$$` -M_i u\le H_i(n)-\left\lfloor n/d_i\right\rfloor D_i\le M_i u,
    \qquad -c_i u\le D_i\le c_i u, `

where $`d_i\ge1` is an integer. Let $`E` be a common upper bound on the
integers $`3M_i+c_i`. Write $`H` for the sum of the actual reference path
values. Change any colors and add any edges on the same occupied vertex
set, obtaining a game of value $`G`.

Take balls of radius $`p+2` in the edited occupied graph. Count the ball
of each recolored vertex, and the union of the two endpoint balls of each
added occupied edge. Let $`r` be the sum of these cardinalities, with
overlaps between different marks counted separately. For every integer
$`C\ge\max(2E,E+3)`,

$$` H-Cr\,u\le G\le H+Cr\,u. `

The local estimate begins with deletion of one stone. The floored length
quotient of its path differs from the sum of the two daughter quotients by
at most one. This accounts for the drift term $`c_i`. Three residuals
contribute $`3M_i`. The {ref "robust-clobber"}[repair induction] pays for
discrepancies near an edit by decreasing $`r`. In particular every occupied
vertex of a terminal marked monochromatic component is covered by a charged
ball. This yields the stated coefficient and hence also the manuscript's
bound with the additional requirement $`C\ge 6(p+2)`.

For `xxo`, $`M=4`, $`d=6` and $`D=u`. One may use $`C=30`. A radius-five
ball on a path contains at most eleven vertices, giving an error of at most
$`330ku` for $`k` recolorings. The application below exposes both endpoints
of the formal inequality. The reference may start in any phase.

```lean
open Xxoxxo Xxoxxo.Robust in
example (w : Word) (phase : ℕ) :
    let h := Robust.value (pathGraph w.length)
      (xxoReference w.length phase)
    let k := 330 * xxoColorChanges w phase
    h - k • up ≤ Xxoxxo.value w ∧
      Xxoxxo.value w ≤ h + k • up :=
  xxo_word_stability w phase
```

All three theorems admit independent statements from the game rules.
Their public proofs are {name}`Xxoxxo.MainResults.original_xxo`,
{name}`Xxoxxo.MainResults.short_torsion_translation_stabilization` and
{name}`Xxoxxo.MainResults.periodic_network_edit_bound`. The
{ref "proof-guide"}[verification appendix] identifies what Comparator
checks about these statements and their proofs.
