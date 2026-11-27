/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Affine.Splitting
import Xxoxxo.Affine.PathTest
import Xxoxxo.Affine.Original
import Xxoxxo.Affine.Octal

open Verso.Genre Manual InlineLean
open Xxoxxo Xxoxxo.Affine

#doc (Manual) "Finite windows for affine periodicity" =>
%%%
tag := "affine-windows"
file := "Finding-a-finite-window"
%%%

# Local splitting

*Proposition.* Suppose a move removes at most $`c` cells and distributes
the survivors over at most $`r` fragments, where $`r,T,d\ge1`. Pad the
fragment list with zero lengths. Assume a fragment of length at least $`T`
can be extended by $`d` cells in a legal move of the same player, preserving
the fragment types, the other fragments, and any fixed summand. Assume the
inverse operation when the longer fragment has length at least $`T+d`.
Suppose the assignments satisfy $`C_\tau(m+d)=C_\tau(m)+D` for $`m\ge T`.
Then the evaluated option sets at length $`n+d` are those at length $`n`
translated by $`D` whenever
$$`n\ge B=rT+(r-1)d+c-r+1.`

*Proof.* At length $`n` the total surviving length is at least $`n-c`.
The bound implies $`n-c>r(T-1)`, so some fragment can grow. Adding $`D`
to its assigned value adds $`D` to the whole option. Conversely,
$`n+d-c>r(T+d-1)` gives a fragment that can shrink in a move at length
$`n+d`. Its proposed value differs from that of the shortened fragment
by exactly $`D`. This proves the two inclusions. The statement in terms
of membership is {name}`Xxoxxo.Affine.split_coordinate_options_shift`.

For a finite impartial octal code, the slots are the two resulting heaps,
and $`c` is the length of the code, equal to the largest allowed removal
size when the last digit is nonzero. A longer retained heap remains
nonempty under shortening to length at least $`T\ge1`. Thus the same code
digit authorizes the move, including its number of nonempty heaps.
Taking $`D=0` gives a sufficient test for equality of Grundy values
$`g(n+d)=g(n)` for $`T\le n<2T+d+c-1`. Sum of the two heap values is
nim-sum. This is {name}`Xxoxxo.Affine.Octal.guy_smith`. Its consequence with
$`T\le n<2T+d+c` is the customary Guy–Smith window, as stated by
{name}`Xxoxxo.Affine.Octal.guy_smith_of_classical_window`.
[Siegel, Theorem 2.4](https://library.slmath.org/books/Book70/files/1006.pdf)

# Periodic interiors on paths

Fix a nonempty background $`p` of length $`a`. A type records two end colors
and a phase for the first interior cell. If a capture at index $`i` leaves
fragments of lengths $`i,n-1-i`, their interior phases are respectively
the parent phase $`s` and $`(s+i+1)\bmod a`. A daughter of length zero or
one can have several endpoint and phase descriptions. One representative
suffices, since the assigned value depends on the word. A period extension with
$`a\mid d` grows the left fragment by changing the source to $`i+d`, or
grows the right fragment by keeping the source at $`i`. Allow $`T\ge2`.
The source and target keep their colors because distances to the
unmodified end stay fixed, and an interior index changes by a multiple
of $`a`. The fragment types agree for the same reason. The inverse selects
the corresponding source on the shorter word, giving the two directions
of {name}`Xxoxxo.Affine.pathOptions_family_shift`.

Here $`r=2` and $`c=1`, so $`B=2T+d`. For the original path parameters
$`T=28` and $`d=6`, the option threshold is $`62`.

```lean
example : splittingThreshold 2 28 6 1 = 62 := rfl
```

For $`n\ge T`, put $`h=T+((n-T)\bmod d)` and
$`j=\lfloor(n-T)/d\rfloor`. If $`G_\tau(n)` is the actual value of the
type, the proposed value is
$$`C_\tau(n)=G_\tau(h)+jD.`
Below $`T` take the actual value. In the literal word construction of the
seed, keep the first $`h-1` stones and the original last stone, so both
end colors agree with type $`\tau`. At lengths below $`T+d` the
assignment is already exact. These are {name}`Xxoxxo.Affine.seedWord` and
{name}`Xxoxxo.Affine.pathProposal_step`.

# Verification with a stock of increments

Let $`k\ge1` and choose a presentation of $`K=kD`. For every type, check
the actual value shift at new lengths $`T+d\le n<B+kd`. At each
reference length $`B\le h<B+kd`, check both witness conditions for
$`K` in the actual cut. The initial shifts identify $`C` with
$`G` through $`B+kd-1`. All fragments of each reference have smaller
length, so these same checks identify its proposed and actual cuts.
Each length $`n\ge B+kd` has a unique expression $`h+jkd` with
$`B\le h<B+kd`. The label and both option sets translate by $`jK`.
The comparison theorem gives the exact shift for all $`n\ge T`.
This is {name}`Xxoxxo.Affine.path_period_of_checks`.

For a lower bound it suffices to check $`C\le G` below $`B`, and then
$`C_h\le Q_h` and the Left witnesses at the references, where $`Q_h`
uses the proposed fragment values. The upper bound uses reversed
inequalities and Right witnesses. These are
{name}`Xxoxxo.Affine.path_lower_of_checks` and {name}`Xxoxxo.Affine.path_upper_of_checks`.

For `xxo`, take $`(T,d,D,k)=(28,6,u,2)`. The original certificate checks
the shifts through $`73` and the witnesses for $`62\le h\le67`.
At $`68\le h\le73` the witness options and the board value are the
translates by $`u` of the ones six cells shorter. Adding $`u`
preserves both witness comparisons. This supplies the full
twelve-length window and proves the original period as an application
of the general theorem. The final specialization is
{name}`Xxoxxo.Affine.xxo_endpoint_periodicity_via_affine`.
