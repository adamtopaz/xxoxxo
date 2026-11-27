/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.RewardClobber

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Game-valued capture rewards" =>
%%%
tag := "rewarded-captures"
file := "Paying-a-reward-on-every-capture"
%%%

Fix a nonempty menu $`\mathcal B` of game bonuses. Every capture lets the
mover choose $`B\in\mathcal B`. Left receives $`B` and Right receives
$`-B` as an ordinary disjunctive summand. Play in an awarded summand
earns no further bonus.

# Reward recursion and the induced map

For a well-founded game form $`G`, define the rewarded form by
recursion on its options,

$$`\mathcal H(G)=
\{\,\mathcal H(Y)+B : Y\in G^{\rm L},\ B\in\mathcal B
\mid \mathcal H(Z)-B : Z\in G^{\rm R},\ B\in\mathcal B\,\}.`

A terminal form maps to zero. The displayed recursion allows an arbitrary
small menu. If the input and all bonuses are short and the menu is finite,
the output is short. With a singleton menu this is recursive heating
with a bonus on every underlying move.

*Theorem.* The reward recursion induces a monotone additive endomorphism
of Conway values. If the menu contains a nonnegative game, this map is an
order embedding. The singleton menu $`\{0\}` recovers the original form.

_Proof._ A move in a sum acts on one summand. If a Left move in $`G` leads
to $`Y`, its counterpart in the rewarded sum leads to
$`\mathcal H(Y+K)+B`. By induction this is
$`(\mathcal H(Y)+B)+\mathcal H(K)`, exactly a Left move in
$`\mathcal H(G)+\mathcal H(K)`. The same correspondence works in both
directions for both players. Exchanging the players exchanges the signs
of all bonuses, giving $`\mathcal H(-G)=-\mathcal H(G)`.

For sign preservation, induct on the proper followers of the underlying
form. If $`G\ge0`, every Right option $`Y` has a Left reply to some
$`Z\ge0`. After Right chooses a bonus $`B` on the opening, Left makes
that underlying reply and chooses the same $`B`. The resulting form
$`(\mathcal H(Z)+B)-B` has the same value as $`\mathcal H(Z)`.
The two-move follower $`Z` is proper, so induction gives
$`\mathcal H(Z)\ge0`. Thus Left wins when Right starts in
$`\mathcal H(G)`. Applying sign preservation to differences gives
monotonicity. Equivalence of forms is mutual comparison, so the
recursion descends to values.

For order reflection, suppose Left has a winning first move in the
original game. Its follower is nonnegative, so choosing a nonnegative
menu entry preserves that winning opening in the rewarded game. This
gives $`\mathcal H(G)\le0\Longrightarrow G\le0`. Apply it to differences
to reflect comparisons. The order embedding preserves strict
inequalities and incomparability. For the singleton zero menu, the
equality of forms follows directly by induction.

```lean
#check Xxoxxo.Robust.Reward.form_add
#check Xxoxxo.Robust.Reward.hom_le_hom_iff
```

# Rewarded star, up, and periodic rows

The rewarded star and up have the respective presentations

$$`S_{\mathcal B}=\{B\mid -B\}_{B\in\mathcal B},\qquad
U_{\mathcal B}=\{B\mid S_{\mathcal B}-B\}_{B\in\mathcal B}.`

All moves from star end board play, and the Right move in up leaves
star with the chosen debt. On an occupied graph,
{name}`Xxoxxo.Robust.mem_form_moves` identifies the raw options with
legal captures. Applying {name}`Xxoxxo.Robust.Reward.mem_form_moves` to
this form attaches the chosen bonus to each such capture.
{name}`Xxoxxo.Robust.Reward.graphValue_eq_hom` identifies the rewarded
graph value with the image of the ordinary graph value.

By the {ref "four-touches"}[ordinary path
formula], $`(\mathtt{xxo})^t` has value $`\lceil t/2\rceil u`. Applying the
homomorphism gives $`\lceil t/2\rceil U_{\mathcal B}` for the rewarded graph.
The same substitution transfers exact formulas and weak inequalities
involving up and star.

```lean
open Xxoxxo Xxoxxo.Robust in
example {ι : Type} (B : ι → IGame.{0}) (t : Nat) :
    Reward.graphValue B (pathGraph (repeatXXO t).length)
      (pathPosition (repeatXXO t)) =
      ((t + 1) / 2) • Game.mk (Reward.upForm B) :=
  Xxoxxo.Robust.Reward.xxoxxo_rewarded B t
```

[Reward recursion on forms](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Reward.lean) · [Graph specialization](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/RewardClobber.lean)
