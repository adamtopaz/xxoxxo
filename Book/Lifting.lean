/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Certificate
import Xxoxxo.Game.Reduction

open Verso.Genre Manual InlineLean
open Xxoxxo

#doc (Manual) "Lifting a cut by two ups" =>
%%%
tag := "lifting"
file := "Why-lift-by-two-ups___"
%%%

# A presentation of two ups

For a cut $`G=\{L\mid R\}`, write $`L+D=\{l+D:l\in L\}`, and similarly for
$`R+D`. These lists account for the moves in the $`G` component of $`G+D`.
The comparison with the translated cut must also account for the moves in
$`D`. The two-step increment for the endpoint proof has the presentation

$$`2u=\{0\mid u+*\}.`

*Proof.* The unshortened sum has the cut $`\{u\mid u+*\}`.
Right can answer its Left move to $`u` by moving to $`*`. This reply is
below the original sum. The identity $`*+*=0` determines the options. Left can start in
$`2u+*` by removing the star, and each Right opening leaves either $`2u`
or $`u`. The residuals are positive, so $`2u+*>0`, which gives
$`*\le2u`.

The reversible-option rule applies. If a Left option $`a` of $`G` has a
Right reply $`b\le G`, let $`H` be the cut formed by replacing $`a` with
the Left options of $`b`. Each new Left option fails to be at least
$`G`, since that would make it at least $`b`. The shared Left options retain the original comparison. The shared Right
options, together with the test for $`H\le H`, give $`H\le G` by Conway comparison.
The test for $`b\le H` also succeeds. All Left options of $`b` occur in $`H`,
and any Right option of $`H` at most $`b` would be a Right option of $`G`
at most $`G`. Therefore $`H\le a` is impossible, as it would imply
$`b\le a` for a Right option of $`a`. This proves $`G\le H`. The lemma
{name}`Xxoxxo.bypass_reversible_left` gives this argument for arbitrary cuts.

Here $`b=*` has the sole Left option zero. The resulting presentation is
{name}`Xxoxxo.two_up_presentation`.

```lean
example : 2 • up = gameFromOptions [0] [up + star] :=
  two_up_presentation
```

# The lifting lemma

*Lemma.* Suppose $`l\in L` and $`r\in R` satisfy
$$`G\le l+2u,\qquad r+u\le G+*.`
Then $`\{L+2u\mid R+2u\}=G+2u`.

*Proof.* The presentation above gives the Left options of $`G+2u` as
$`L+2u` together with $`G`. The Right options are $`R+2u` together with
$`G+u+*`. The first inequality permits deletion of the extra Left option.
Adding $`u` to the second gives $`r+2u\le G+u+*`, so Right can discard
the extra Right option. The sum expansion followed by these two applications
of domination is {name}`Xxoxxo.gameFromOptions_translate_two_up`.

For example, take $`(\mathtt{xxo})^{21}`, worth $`11u`. The capture from
index $`1` to index $`2` leaves a singleton and a $`61`-cell word worth
$`10u`. The capture from index $`2` to index $`1` leaves `xo` and twenty
whole blocks, worth $`*+10u`. The tests are $`11u\le12u` and
$`11u+*\le11u+*`. The reference certificate for this board supplies
these options in {name}`Xxoxxo.bounded_witnesses`. Each is the
first legal option in its player's generated list, at zero-based index `0`.

```lean
example : split (repeatXXO 21) .x 1 .right =
    ([.x], .x :: repeatXXO 20) := rfl

example : Legal (repeatXXO 21) .x 1 .right := by decide

example : split (repeatXXO 21) .o 2 .left =
    ([.x, .o], repeatXXO 20) := rfl

example : Legal (repeatXXO 21) .o 2 .left := by decide
```
