/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Affine.Applications
import Xxoxxo.Decorated.Caps

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Following a result into Lean" =>
%%%
tag := "proof-guide"
%%%

Take a concrete question. What does the proof guarantee for $`31` copies of `xxxo`?
There are $`124` stones. The theorem gives a lower bound of $`31u`. Here is how to trace
that assertion all the way from arithmetic on block counts to the checked moves.

1. At $`t=13` the board has length $`52`, still in the seed range. Its checked value is
   at least $`13u+*`. From thirteen blocks to thirty-one is nine steps of two blocks.
   Nine copies of $`2u+*` add $`18u+*`, which cancels the seed's star. Thus the
   _proposal_ at thirty-one blocks is at least $`31u`.
2. To compare the proposal with the actual game, compress $`124` into the reference
   interval $`106,\ldots,113`. It lands at $`108`, with two more eight-cell steps needed.
   The reference comparison and Left witness at $`108` work for its own phase and endpoints.
   The {ref "affine-comparison"}[comparison theorem] transports that evidence and inducts
   on shorter fragments. This gives $`C(124)\le G(124)`.
3. The finite proof at $`108` enumerates the actual legal captures. Each option is the
   sum of _proposed_ values for its two resulting words. Some of those words are longer
   than the seed range and require another application of the seed rule. A concrete
   Left option, together with its comparison proof, closes the witness obligation.

The arithmetic and the final composition appear in {name}`Xxoxxo.Affine.xxxo_whole_lower`.
The uniform bound is {name}`Xxoxxo.Affine.xxxo_endpoint_lower`.
[Application proofs](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Applications.lean) · [Finite lower-bound statements](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Finite/Lower.lean) · [Replay of proposed moves](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/ProposalReflection.lean)

# Source map

:::table +header (align := left)
*
  * Find the argument for
  * Start in the source
*
  * From the two row widths to a cutoff for actual short games
  * [Row stabilization](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/Stabilization.lean) and [subgroup bridge](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/TorsionSubgroup.lean)
*
  * From individual repair moves to the bound on edited networks
  * [Game comparison](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/GraphStability.lean) and [periodic networks](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Robust/PathNetworks.lean)
*
  * An ordinary Clobber capture and its two fragments
  * [Words](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Board/Words.lean)
*
  * The original induction, including its six reference lengths
  * [Periodicity](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Periodicity.lean)
*
  * Moves in several increments and comparison of recursive states
  * [Cut](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Cut.lean) and [Comparison](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Comparison.lean)
*
  * The two inclusions for a path, and the finite path tests
  * [Path](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Path.lean) and [PathTest](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/PathTest.lean)
*
  * Reading the original conjecture as an affine theorem
  * [Original](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Original.lean)
*
  * A white reply on even runs, or the single path left by a cycle move
  * [EvenRuns](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/EvenRuns.lean) and [Cycle](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Cycle.lean)
*
  * The finite normal-play criterion for an octal code
  * [Octal](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Affine/Octal.lean)
*
  * Why one untouched copy represents every additional copy
  * [Stock](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Decorated/Stock.lean)
*
  * The four cap formulas and the transport of their witnesses
  * [Caps](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/Decorated/Caps.lean)
:::

# Auditing a main theorem with Comparator

The challenge specifies three statements using only upstream game theory and
Mathlib. Start with `OriginalXXO`. It puts stones on a path with $`3t` vertices
and colors vertex $`i` white precisely when $`i\equiv2\pmod3`. Follow
`pathValue` to `graphForm`. Each option chooses adjacent opposite-colored
occupied vertices, erases the source, and sets the target to the moving color.
The occupied count drops at each capture. The conclusion compares the Conway
value of this tree with $`\lceil t/2\rceil u`.
[Standalone challenge](https://github.com/adamtopaz/xxoxxo/blob/main/Challenge.lean)

For `ShortTorsionTranslationStabilization`, inspect the two winning flags and
the hypotheses on presentations of the finite subgroup. For
`PeriodicNetworkEditBound`, inspect the clean path residuals in `PeriodicMotif`
and the sum over occupied balls in `editCharge`. All three targets appear at
the end of the same file. Its only proof holes mark those targets.

Run `lake comparator` from the repository on Linux with Bubblewrap installed.
Comparator builds the challenge and solution in separate environments, checks
agreement of the statements and the definitions they depend on, and runs the
Lean kernel on the solution proofs. The configuration permits propositional
extensionality, choice and quotient soundness. The bridges in
`MainResults` identify the challenge's definitions with the games, paths,
torsion cuts and edit charges used throughout the book.
[Comparator configuration](https://github.com/adamtopaz/xxoxxo/blob/main/comparator.json) · [Proof bridges](https://github.com/adamtopaz/xxoxxo/blob/main/Xxoxxo/MainResults.lean)

# Replaying the checks

From a checkout, `lake build Xxoxxo Book` checks the library and elaborates the book's Lean
references. Run `lake env lean scripts/Audit.lean` to see the transitive axiom dependencies
of the published theorems. The audit fails on an axiom outside Lean's standard
`propext`, `Classical.choice` and `Quot.sound`.

The certificate generators use ordinary Python. They propose finite short-game computations, including
shorter presentations of sums. To use a proposed equality, Lean proves both comparisons.
For a board, the proof also identifies the words left by every legal move. The bounded
stocks use a separate finite search in Lean, with a theorem relating the Boolean result
to winning the comparison game. [Build and regeneration commands](https://github.com/adamtopaz/xxoxxo#reproduce-the-proof-and-book)
