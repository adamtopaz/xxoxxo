/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.RewardClobber

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Paying a reward on every capture" =>
%%%
tag := "rewarded-captures"
%%%

Suppose the mover can choose a bonus from a menu. Black receives the chosen game
$`B` and White receives $`-B`. A player can make later moves in a bonus game in
the ordinary way. Only a capture earns a reward. This distinction matters as soon
as a nonterminal bonus appears on the board.

# Build the rewarded game before passing to values

Write $`H(G)` for the rewarded form. If Left can move from $`G` to $`Y`, her
moves in $`H(G)` include $`H(Y)+B` for every bonus $`B`. A Right move gives
$`H(Y)-B`. A terminal position still has no options. This recursion applies to
any well-founded game form. The index set for the rewards may be any small
type. A finite menu of short bonuses preserves shortness.

Every move in $`G+K` is made in one summand. For example, a Left move in $`G`
to $`Y` has rewarded option $`H(Y+K)+B`. By induction this is
$`(H(Y)+B)+H(K)`, a move in the first summand of $`H(G)+H(K)`.
The argument covers both players and both directions of the option correspondence.
Exchanging the players also negates each reward, giving $`H(-G)=-H(G)`.

{name}`Xxoxxo.Robust.Reward.mem_form_moves` is the move equation, and
{name}`Xxoxxo.Robust.Reward.form_add` proves equality at the level of game
forms. This is why moves _in_ an awarded summand get their ordinary options.

# Copy the reward on a winning reply

Suppose $`G\ge0`. If Right opens in $`G`, Left has a reply to some $`Z\ge0`.
In the rewarded game Right may choose any $`B` on that opening. Left makes
the same board reply and chooses that same $`B`. The two awarded summands
cancel in value, leaving $`H(Z)\ge0` by induction. It follows that $`H`
preserves nonnegativity. Apply this to a difference of two games to obtain
monotonicity. Applying it in both directions shows that equivalent forms have
equivalent rewarded forms. The induced map on values is an additive homomorphism.

If a single menu entry is nonnegative, Left can use it on a winning opening
and keep the successor nonnegative. The corresponding negative award favors
Right on a winning Right opening. So the map also reflects comparisons.
{name}`Xxoxxo.Robust.Reward.form_nonneg` gives the reply argument and
{name}`Xxoxxo.Robust.Reward.hom_le_hom_iff` states the order equivalence.
A menu consisting of the single bonus zero recovers the original game form.

# Read an old formula under the new rule

The rewarded star, $`S`, offers each mover a choice of bonus and ends the
underlying board. In the rewarded up, $`U`, a Left move has the same effect,
whereas a Right move leaves $`S-B`. Thus

$$`S=\{B\mid -B\}_{B\in\mathcal B},\qquad
U=\{B\mid S-B\}_{B\in\mathcal B}.`

The original row has value $`\lceil t/2\rceil u`. Apply additivity and substitute
$`U` for $`u`. The same substitution of $`U,S` in any exact formula is justified
by the homomorphism, and each weak bound transfers by monotonicity.

{docstring Xxoxxo.Robust.Reward.xxoxxo_rewarded}

The left side of the theorem starts at the actual occupied path graph. The
proof identifies its ordinary value with the word evaluator, uses the four-touch
theorem, and evaluates the image of up. [Reward recursion](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Reward.lean) · [Graph specialization](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/RewardClobber.lean)
