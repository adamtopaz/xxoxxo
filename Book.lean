/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/

import VersoManual
import Book.MainResults
import Book.Play
import Book.Comparison
import Book.Strategies
import Book.Limits
import Book.Endpoints
import Book.Windows
import Book.FourTouches
import Book.Lifting
import Book.Induction
import Book.Consequences
import Book.Decorations
import Book.Robustness
import Book.Branching
import Book.NonAffine
import Book.Rewards
import Book.Verification
import Book.Guide

open Verso.Genre Manual

#doc (Manual) "Robust Clobber and periodic games" =>
%%%
shortTitle := "Robust Clobber"
%%%

*Abstract.* Let $`q=\mathtt{xxo}` be the path of two black stones followed by one white
stone, and let $`u=\{0\mid *\}`. We prove the conjecture of Albert, Grossman,
Nowakowski and Wolfe that concatenating $`t` copies of $`q` gives the Conway value

$$`\operatorname{val}(q^t)=\left\lfloor\frac{t+1}{2}\right\rfloor u.`

The essential periodicity holds for all twelve choices of phase and endpoint
colors. Adding six cells to any such path of length at least $`28` adds one $`u`.
A finite comparison of translated option sets proves the identity, with exact
checks on paths of length at most $`67`. More generally, translate each option of a short cut by $`nD` and
subtract $`nD` from the resulting game. The outcomes of this residual
against every fixed short probe stabilize at an explicit cutoff when $`D\ge0`
and its options lie in a finite subgroup with follower-closed short
presentations. A second theorem treats edits to networks of periodic paths.
After recolorings and edge additions, the new value lies between the
reference value minus and plus $`Cr\,u`, where $`r` counts the occupied
neighborhoods of the edits. The {ref "main-theorems"}[main theorems] state these hypotheses and bounds precisely.

The distinction between concatenation and disjunctive sum is already visible
at six stones. A single $`q` has value $`u`. Two copies separated by a vacancy
have value $`2u`, since a capture must stay in one component. On the unbroken
path $`q^2` a capture across the join is possible, and the value is again $`u`.
Albert, Grossman, Nowakowski and Wolfe published the general formula as Conjecture 3.3 in 2005.
Folkersen, Bashir, Tavakoli and Müller verified it through $`28` blocks by
computation. [Conjecture 3.3](https://sites.ualberta.ca/~hayward/papers/AGNW.pdf) · [SEGClobber](https://link.springer.com/chapter/10.1007/978-3-032-23657-9_2)

The proof separates two operations that look alike on a diagram. Lengthening a
daughter of a capture translates the value of that option. Translating all the
options of a game need not translate its value. The {ref "cut-theory"}[comparison
theory] supplies the missing implication, and the {ref "path-period"}[path proof]
identifies the options to which it applies. The {ref "robust-clobber"}[graph-edit
theorem] uses a different induction, pairing captures on a damaged board with
moves on a clean reference. Lean excerpts at these steps identify the mathematical
objects, the induction hypotheses and the finite obligations checked by the kernel.

{include 1 Book.MainResults}

{include 1 Book.Play}

# Translation of partizan cuts
%%%
tag := "cut-theory"
file := "Translated-cuts"
%%%

Write $`Q(S)=\{L+S\mid R+S\}` for a cut whose options have all been shifted
by $`S`. To compare $`Q(S)` with $`A+S` one must account for moves in $`S`
on the latter side. Direct witnesses answer such a move immediately. A bounded
strategy may defer the answer. For repeated copies of one increment, finite
torsion permits a complete comparison by a finite table of outcomes.

{include 2 Book.Comparison}

{include 2 Book.Strategies}

{include 2 Book.Limits}

# The six-cell period
%%%
tag := "path-period"
file := "Periodicity"
%%%

A capture on a path leaves two intervals. This makes induction on length
possible, provided the induction hypothesis allows both exposed endpoint
colors. We establish the geometric shift of the options first. We then give two
proofs that the parent gains one up. The first stops a comparison after four
copies of the stock have been touched. The original proof uses a presentation
of two ups and transports a pair of witnesses through the induction.

{include 2 Book.Endpoints}

{include 2 Book.Windows}

{include 2 Book.FourTouches}

{include 2 Book.Lifting}

{include 2 Book.Induction}

# Periodic and decorated paths
%%%
tag := "path-applications"
file := "Path-applications"
%%%

The same splitting argument applies to other motifs once their shifts and
reference comparisons have been certified. The conclusions range from an
exact period with zero increment to a one-sided bound. Fixed caps change
the reference families and can change even the first nonzero value.

{include 2 Book.Consequences}

{include 2 Book.Decorations}

{include 1 Book.Robustness}

# Exact families and obstructions
%%%
tag := "graph-examples"
file := "Exact-families"
%%%

A long periodic interior is one source of a tractable value. Indistinguishable
leaves and conserved residues supply two others. In the opposite direction, a
path with a single white stone admits a sequence of values with no additive
period. The last example also explains why the graph theorem requires both
colors in each periodic motif.

{include 2 Book.Branching}

{include 2 Book.NonAffine}

{include 1 Book.Rewards}

# Certificates and verification
%%%
tag := "formal-evidence"
file := "Verification"
%%%

The finite hypotheses used above are statements about legal play in ordinary
Clobber. Their proofs begin with lists of moves and end with inequalities in
the Conway order. We describe that passage explicitly and then follow a
numerical lower bound from its initial window to a longer word.

{include 2 Book.Verification}

{include 2 Book.Guide}
