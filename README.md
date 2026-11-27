# The xxoxxo conjecture

**[Read the illustrated proof →](https://adamtopaz.github.io/xxoxxo/)**

Put `t` copies of `xxo` next to one another on a path and play linear Clobber. One block is worth ↑, two blocks are still worth ↑, and three are worth 2↑. For every natural number `t`, the game value is ⌈t/2⌉ · ↑. This is Conjecture 3.3 of Albert, Grossman, Nowakowski and Wolfe in [*An Introduction to Clobber*](https://math.colgate.edu/~integers/a1int2003/a1int2003.pdf).

The Lean proof establishes a stronger period for all twelve choices of interior phase and endpoint colors. Extending a board of length at least 28 by six cells in the same phase adds one ↑. A finite certificate supplies the initial values and move comparisons. Strong induction proves the period at every subsequent length.

## The Lean theorems

```lean
import Xxoxxo
open Xxoxxo

#check xxoxxo_conjecture
-- (t : ℕ) → value (repeatXXO t) = ((t + 1) / 2) • up

#check endpoint_periodicity
-- (n : ℕ) → (ends : Ends) → 28 ≤ n →
--   value (family (n + 6) ends) = value (family n ends) + up
```

The [board model](Xxoxxo/Board/Words.lean) represents a word as a list of stones. Its [value](Xxoxxo/Board.lean) lies in the ordered group `Game` from [CombinatorialGames](https://github.com/vihdzp/combinatorial-games). The [induction](Xxoxxo/Periodicity.lean) takes its finite hypotheses explicitly. The [final theorems](Xxoxxo/Conjecture.lean) discharge them with the [checked certificate](Xxoxxo/Certificate.lean). The [source manuscript](xxoxxo_proof.tex) includes the original mathematical argument and Python checker.

## Reproduce the proof and book

With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root. The toolchain and dependency revisions are pinned.

```sh
lake exe cache get
lake build Xxoxxo
lake env lean scripts/Audit.lean
lake build Book
lake run versoMain Render.lean --output _out
python3 -m http.server --directory _out/html-multi 8000
```

Open `http://localhost:8000/` to read the book. The audit checks the transitive axioms of both public theorems against `propext`, `Classical.choice`, and `Quot.sound`.

The checked-in certificate can be regenerated with `python3 scripts/generate_certificate.py` (Python 3.10 or later, standard library). The generator proposes game nodes, comparisons, sums and board evaluations. Lean constructs and checks proofs for these proposals against the legal moves of the actual words. CI regenerates the data, builds the theorems, checks the axioms and publishes the Verso book.

## License

The Lean code, certificate tools and data, and Verso book are released under the [Apache License 2.0](LICENSE).
