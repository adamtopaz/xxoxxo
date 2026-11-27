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
file := "A-path-with-no-additive-period"
%%%

*Theorem.* Let $`A_n` be the value of $`\mathtt{x}^n\mathtt{o}\mathtt{x}^{n+1}`.
For every positive integer $`d`, every Conway game $`D`, and every cutoff
$`N`, some $`n\ge N` satisfies $`A_{n+d}\ne A_n+D`. The obstruction comes
from strict decrease of the successive gains at fixed arm parity.

```lean
open Xxoxxo in
example (d : Nat) (hd : 0 < d) (D : Game.{0}) (N : Nat) :
    ¬ ∀ n ≥ N, value (oneWhite (n + d) (n + d + 1)) =
      value (oneWhite n (n + 1)) + D :=
  Xxoxxo.Robust.oneWhite_no_affine_tail d hd D N
```

# End-stone values

Let $`E_a` be the value of a white stone at the end of a run of $`a`
black stones. For $`a>0`, Left's capture removes the only white stone.
Right's capture leaves a shorter black run with an end white stone.
Hence $`E_{a+1}=\{0\mid E_a\}` for $`a\ge0` and $`E_0=0`.
In particular $`E_1=*` and $`E_2=u`.

The recurrence uses the shortened stock presentations

$$`ku=\{0\mid(k-1)u+*\}\quad(k\ge1),\qquad
ku+*=\{0\mid(k-1)u\}\quad(k\ge2).`

For the first identity, the case $`k=1` is the definition of up. At
$`k\ge2`, the proposed cut $`P` is at least $`(k-1)u` by the induction
hypothesis and monotonicity in the Right option. The Left options of
$`(k-2)u+*` are below $`(k-1)u`, using $`*<2u`, and its value is strictly
below the Right option of $`P`. Thus $`(k-2)u+*\le P`. This is a Right option
of $`(k-1)u`, so it rules out $`P\le(k-1)u`. The raw sum of $`k` ups has
Left option $`(k-1)u` and the same Right option as $`P`. Conway comparison
and $`0\le(k-1)u` give equality.

For the second identity, adding a star to the shortened pure stock gives
Left options $`*,ku` and Right options $`(k-1)u,ku`. At $`k=2` direct
comparison gives $`\{0\mid u\}`. At $`k\ge3`, the proposed cut is at least
$`(k-1)u+*` by induction and monotonicity, and at least zero because its
Right option is positive. Star has the reply zero, and $`ku` has the
reply $`(k-1)u+*`. Neither Left option of the displayed sum obstructs the
comparison with the proposed cut. Its other comparison follows from
$`0\le ku` and the shared Right option $`(k-1)u`.

It follows from the recurrence that $`E_{2k+1}=2ku+*` and
$`E_{2k+2}=(2k+1)u` for $`k\ge0`. This is also the single-recoloring
example in the {ref "robust-clobber"}[graph-edit theorem].

```lean
#check Xxoxxo.Robust.nsmul_up_presentation
#check Xxoxxo.Robust.nsmul_up_add_star_presentation
#check Xxoxxo.oneWhite_end
```

# Two-arm cuts

In the middle-white position, a Left capture still gives zero. Right can
enter either arm, leaving end-stone values $`E_{n-1}` and $`E_n`. Put
$`m=n-2` and $`e=(n-1)\bmod2` for $`n\ge2`. Then $`A_n=F_m` for

$$`F_m=\{0\mid r_m,s_m\},\quad
r_m=mu+e*,\quad s_m=(m+1)u+(1-e)*.`

For the following comparisons keep $`e` fixed while changing $`m`.
The two parity formulas of the actual words are
{name}`Xxoxxo.Robust.oneWhite_even_arms` and
{name}`Xxoxxo.Robust.oneWhite_odd_arms`.

For $`m\ge2`, the shortened stock presentations give
$`(m-1)u\le F_m\le(m+2)u`. For the lower bound, the Left option zero rules
out $`F_m\le0`, and neither Right option of $`F_m` is at most $`(m-1)u`.
For the upper bound, one Right option of $`F_m` is at most
$`(m+1)u+*`, the Right option of $`(m+2)u`. Similarly $`mu\le F_{m+1}`,
with $`(m+1)u\le F_{m+1}` when $`e=1`. Therefore the pure Right option
of $`F_m` lies at most $`F_{m+1}`, ruling out $`F_{m+1}\le F_m`.

The two translated Right options of $`F_m+u` agree with those of
$`F_{m+1}`. The reflexive comparison of $`F_m+u` with itself rules
out any of its Right options being at most $`F_m+u`. Its Left options are $`u`
and $`F_m`. The inequality $`u<mu\le F_{m+1}` and the obstruction
from the pure Right option of $`F_m` rule out either Left option
being at least $`F_{m+1}`. Therefore $`F_m+u\le F_{m+1}`.

To see strictness, compare the extra Right option $`F_m+*` with
$`F_{m+1}`. Its Left options are $`*` and $`F_m`. The first is
strictly below $`F_{m+1}` by $`*<2u\le mu\le F_{m+1}`, and the
second gives the same obstruction as before. The Right options of
$`F_m+*` include $`s_m+*=r_{m+1}` and $`r_m+*\le s_{m+1}`.
Each Right option of $`F_{m+1}` is at least one of these, so
$`F_m+*\le F_{m+1}`. This rules out $`F_{m+1}\le F_m+u`, proving
the strict comparison in {name}`Xxoxxo.Robust.armCut_add_up_lt_succ`.

# Strict midpoint inequality

For $`m\ge5`, write $`V=2F_{m+1}` and $`W=F_m+F_{m+2}`. The Left options
of $`W` are at most $`(m+4)u<2mu\le V`. Each Right option
$`\rho_{m+1}+F_{m+1}` of $`V`, with $`\rho=r` or $`s`, lies above the
Right option $`\rho_{m+2}+F_m` of $`W` by $`F_m+u<F_{m+1}`. This proves
$`W\le V`.

The Right option $`X=r_{m+2}+F_m` of $`W` witnesses strictness.
Its Left options are $`r_{m+2}` and $`F_m`, both below $`V`.
Subtracting $`X` from the Right options of $`V` gives
$`E=F_{m+1}-F_m-u>0` and $`E+u+*`. The latter cannot be nonpositive
because $`u+*` is incomparable with zero. The order test gives
$`X\le V`, so $`V\le W` fails. In particular

$$`F_{m+2}-F_{m+1}<F_{m+1}-F_m.`

Summing the strict inequalities makes every fixed positive-length
difference $`F_{m+d}-F_m` strictly decrease in $`m` past the threshold.
An eventual shift for $`A_n` of length $`d` and increment $`D` would
also give the even shift $`2d` with increment $`2D`. Restricting to
one parity would then give the same difference for two consecutive
indices of that parity, contradicting strict decrease.

```lean
#check Xxoxxo.Robust.armCut_strict_midpoint
#check Xxoxxo.Robust.arm_span_decreases
```

The previous results keep the capture rule fixed. A
{ref "rewarded-captures"}[game-valued reward] induces a map on values that
transfers exact formulas and weak inequalities to the new rule.
