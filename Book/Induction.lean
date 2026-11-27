/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Certificate
import Xxoxxo.Conjecture

open Verso.Genre Manual InlineLean
open Xxoxxo

#doc (Manual) "The endpoint and repetition theorems" =>
%%%
tag := "induction"
file := "From-finite-checks-to-every-length"
%%%

# The finite hypotheses

Write $`g_n^\tau` for the value at length $`n` and endpoint type $`\tau`,
and let $`C` be the assignment given by the seeds at lengths $`28,\ldots,33`
and the gain $`u` per six cells. The original proof uses the following checks.

:::table +header (align := left)
*
  * Range
  * Assertion
  * Number
*
  * $`34\le n\le73`, all endpoint types
  * $`g_n^\tau=g_{n-6}^\tau+u`
  * 480 equalities
*
  * $`62\le h\le67`, all endpoint types
  * Legal options $`l,r` with $`g_h^\tau\le l+2u` and $`r+u\le g_h^\tau+*`
  * 144 witness comparisons
*
  * $`0\le t\le24`
  * $`\operatorname{val}((\mathtt{xxo})^t)=\lfloor(t+1)/2\rfloor u`
  * 25 equalities
:::

Each equality is verified in both directions of Conway order. Each witness
uses an actual capture and one comparison. The finite assertions are
{name}`Xxoxxo.bounded_shift`, {name}`Xxoxxo.bounded_witnesses`, and
{name}`Xxoxxo.bounded_main`.

# Identifying the assignment

*Theorem.* Every endpoint type satisfies $`g_{n+6}^\tau=g_n^\tau+u` for
$`n\ge28`.

*Proof.* We prove $`C(W_n^\tau)=g_n^\tau` by strong induction on $`n`,
simultaneously for all types. The equality holds through length $`33`
by the assignment. The checked shifts extend it through $`73`, since each
check reduces to the length six cells shorter in the same type.

Let $`n\ge74`, put $`m=n-12`, and take
$$`h=62+((m-62)\bmod6),\qquad j=\left\lfloor(m-62)/6\right\rfloor.`
Then $`62\le h\le67` and $`m=h+6j`. Every fragment of every capture
at lengths $`h,m,n` is shorter than $`n`, so each option sum of assigned
fragment values equals its actual value. At $`h` and $`m` the board
values also agree with their labels by the induction hypothesis. In
particular $`g_m^\tau=g_h^\tau+ju`.

Iterating option translation from $`h` to $`m` carries the reference
witness options to $`l+ju` and $`r+ju`. Adding $`ju` to the two
inequalities at $`h` gives the witness inequalities for $`g_m^\tau`.
Two further six-cell translations give the option sets at $`n` as
those at $`m` translated by $`2u`. The lifting lemma identifies this
cut with $`g_m^\tau+2u=C(W_n^\tau)`. Thus the assignment is exact and
its six-cell step is the step of the true value. This induction is
{name}`Xxoxxo.endpoint_periodicity_of_finite_checks`.

```lean
example (n : ℕ) (e : Ends) (h : 28 ≤ n) :
    value (family (n + 6) e) = value (family n e) + up :=
  endpoint_periodicity_of_finite_checks
    bounded_shift bounded_witnesses n e h
```

At the first induction length, $`n=74`, one has $`m=h=62` and $`j=0`.
At $`n=80`, the same reference $`h=62` is used with $`m=68` and $`j=1`.

# Whole repetitions

For $`t>0`, the word $`(\mathtt{xxo})^t` has length $`3t`, phase $`1`,
and endpoints $`\mathtt{x},\mathtt{o}`. This is
{name}`Xxoxxo.repeatXXO_eq_family`. If $`t\ge25`, the shorter word with
$`t-2` blocks still has length at least $`28`. Applying the endpoint
theorem adds one up from $`t-2` to $`t`. The coefficient satisfies
$$`\left\lfloor\frac{t+1}{2}\right\rfloor
  =\left\lfloor\frac{(t-2)+1}{2}\right\rfloor+1.`

The checked values at $`0\le t\le24` start both parities. Consequently
$`\operatorname{val}((\mathtt{xxo})^t)=\lfloor(t+1)/2\rfloor u
=\lceil t/2\rceil u` for every $`t\in\mathbb N`. The proof from an
arbitrary verified endpoint shift is {name}`Xxoxxo.repeats_of_endpoint_periodicity`.

```lean
example (t : ℕ) :
    value (repeatXXO t) = ((t + 1) / 2) • up :=
  repeats_of_endpoint_periodicity endpoint_periodicity t
```
