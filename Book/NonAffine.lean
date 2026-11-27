/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Robust.NonAffine

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A path with no additive period" =>
%%%
tag := "no-affine-tail"
%%%

Put a single white stone between black arms of lengths $`n` and $`n+1`.
Both arms grow by one at every step. The resulting path values have no
eventual additive period, even if we are free to choose the period and the
game added. The obstruction already appears when we compare boards of one
fixed parity.

# First put white at an end

On a path of $`a` black stones followed by one white, Left can remove the
only white stone. Right has a single move that leaves white at the end of
a black run shorter by one. Thus the value satisfies
$`E_{a+1}=\{0\mid E_a\}`, with $`E_0=0`. This gives $`E_1=*`, $`E_2=u`,
and in general $`E_{2k+1}=2ku+*` and $`E_{2k+2}=(2k+1)u`.
{name}`Xxoxxo.oneWhite_end` proves both parities from actual captures.
This also explains why a bound for local defects needs a mixed background.
On the all-black path a single terminal color flip can have unbounded effect.

The recurrence uses two presentations with short option lists,

$$`ku=\{0\mid(k-1)u+*\}\quad(k\ge1),\qquad
ku+*=\{0\mid(k-1)u\}\quad(k\ge2).`

For the first, call the proposed cut $`P`. Induction and monotonicity in the
right option give $`(k-1)u\le P`. For $`k\ge2`, all Left options of
$`(k-2)u+*` lie strictly below $`(k-1)u`, using $`*<2u`, and the sole Right
option of $`P` lies strictly above $`(k-2)u+*`. Hence $`(k-2)u+*\le P`.
As this is a Right option of $`(k-1)u`, it rules out $`P\le(k-1)u`.
This settles the comparison with the raw stock whose Left option is $`(k-1)u`.

Adding a star to the shortened pure cut gives Left options $`*,ku` and Right
options $`(k-1)u,ku`. At $`k=2` direct comparison gives $`\{0\mid u\}`.
For the induction step the proposed cut lies above zero and above
$`(k-1)u+*`, by the preceding star-bearing presentation and monotonicity.
Consequently neither Left option obstructs the upper comparison. Star can
reply to zero and $`ku` can reply to $`(k-1)u+*`. On the Right the smaller
pure stock suffices. {name}`Xxoxxo.Robust.nsmul_up_presentation` and
{name}`Xxoxxo.Robust.nsmul_up_add_star_presentation` contain the two inductions.

# Compare the two exits

With white in the middle, Left still gets zero. Right chooses which arm
to enter, giving the two end values just calculated. Write $`m=n-2` and fix
the parity $`e` of the shorter follower. Set

$$`F_m=\{0\mid r_m,s_m\},\quad r_m=mu+e*,\quad s_m=(m+1)u+(1-e)*.`

Keep $`e` fixed when increasing $`m` in the comparisons below. Actual paths
alternate between the two choices of $`e`.
{name}`Xxoxxo.Robust.oneWhite_even_arms` and {name}`Xxoxxo.Robust.oneWhite_odd_arms`
make this distinction explicit.

For $`m\ge2`, compare $`F_m` to pure stocks using their shortened presentations.
The result is $`(m-1)u\le F_m\le(m+2)u`. For the lower bound, zero is a
Left option of $`F_m` and neither Right option is at most $`(m-1)u`.
For the upper bound one of the Right options of $`F_m` is at most
$`(m+1)u+*`. The same lower comparison gives $`mu\le F_{m+1}`, strengthened
to $`(m+1)u\le F_{m+1}` when $`e=1`. In particular the _pure_ Right option
of $`F_m` is at most $`F_{m+1}`. This prevents $`F_{m+1}\le F_m`.

Now add one up to $`F_m`. The Right options inherited from the cut are exactly
the two Right options of $`F_{m+1}`. Neither Left option, $`u` or $`F_m`,
lies above $`F_{m+1}`. So $`F_m+u\le F_{m+1}`. Its extra Right option
$`F_m+*` actually lies at most $`F_{m+1}`. Its two Left options fail to
obstruct that comparison, and adding a star exchanges the parities on the
two exits. This rules out equality.
{name}`Xxoxxo.Robust.armCut_add_up_lt_succ` formalizes the strict step.

# Why the successive gains cannot repeat

Put $`V=2F_{m+1}` and $`W=F_m+F_{m+2}`, with $`m\ge5`. Each Left option
of $`W` is bounded by $`(m+4)u<2mu\le V`. Each Right option of $`V`
is above the corresponding Right option of $`W` by the strict step.
Thus $`W\le V`. To make this strict, look at the Right option
$`X=r_{m+2}+F_m` of $`W`. Its two Left options lie below $`V` by the
same bounds and the one-option presentations above. Subtracting $`X`
from a Right option of $`V` gives either $`E=F_{m+1}-F_m-u>0` or
$`E+u+*`. The second difference cannot be nonpositive, since that
would imply $`u+*\le0`. Thus $`X\le V` and $`V\not\le W`.

Subtracting the two middle terms says exactly that the successive
differences $`F_{m+1}-F_m` strictly decrease. A sum of any fixed positive
number of consecutive differences strictly decreases as we advance its
starting index. If an additive period existed for the actual paths,
composing it with itself would give an even period. Applying that even
shift at two consecutive indices of the same parity would give the same
sum twice, contradicting strict decrease.

{docstring Xxoxxo.Robust.oneWhite_no_affine_tail}

The formal chain passes from {name}`Xxoxxo.Robust.armCut_strict_midpoint`
to {name}`Xxoxxo.Robust.arm_span_decreases` before returning to actual
words. [Midpoint comparisons](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/TwoArms.lean) · [Exclusion of all periods](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/NonAffine.lean)
