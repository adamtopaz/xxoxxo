# Robust Clobber and periodic games

**[Read the illustrated proof and Lean companion](https://adamtopaz.github.io/xxoxxo/)**

Start with a row of `t` copies of `xxo`. In normal-play Clobber its value is
⌈t/2⌉ copies of ↑. This is Conjecture 3.3 of Albert, Grossman, Nowakowski and Wolfe.
The book follows a capture through the proof of the conjecture, then develops finite tests
for exact values and one-sided bounds in partizan games.
[*An Introduction to Clobber*](https://sites.ualberta.ca/~hayward/papers/AGNW.pdf)

The library also treats cycles, arbitrary periodic interiors, fixed decorations, and
independently varying lengths. Its comparison theorem allows several game-valued increments.
A second theorem certifies finite strategies when an immediate domination witness is unavailable.
The four-touch proof derives the conjecture from boards of at most 67 cells. Graph Clobber
connects these word calculations to occupied graphs and to rules with game-valued rewards.

## Using the library

```lean
import Xxoxxo
open Xxoxxo

#check xxoxxo_conjecture                    -- The original repeated-block proof
#check Affine.xxoxxo_conjecture_via_affine   -- The same statement from the general theorem
#check Robust.xxoxxo_conjecture_four_touch   -- The independent 67-cell proof
#check Robust.Reward.xxoxxo_rewarded         -- Pay a chosen bonus on each capture
#check Affine.xxo_cycle_value                -- Closing the path gives one exceptional cycle
#check Affine.xxxo_whole_lower               -- An explicit one-sided bound
#check Decorated.capped_repeat_value         -- Four formulas for two monochromatic caps
#check Decorated.stock_translation_identity -- A bounded strategy beyond direct domination
```

| Entry point | Contents |
| --- | --- |
| [Game](Xxoxxo/Game.lean) and [Board](Xxoxxo/Board.lean) | Finite game presentations, legal Clobber captures, and their values |
| [Conjecture](Xxoxxo/Conjecture.lean) | The original endpoint theorem and repeated-block conjecture |
| [Affine](Xxoxxo/Affine.lean) | Comparison, local splitting, the Guy–Smith criterion, path and cycle applications, and even runs |
| [Decorated](Xxoxxo/Decorated.lean) | Bounded strategy comparison, coordinate windows, and decorated paths |
| [Robust](Xxoxxo/Robust.lean) | Graph games, positive exits, outcome profiles, order bounds and rewarded captures |

The organizing manuscript is [*Robust Clobber and limits of partizan games*](robust_clobber.tex).
Its foundations are [the original conjecture](xxoxxo_proof.tex),
[affine periodicity](affine_periodicity.tex), and [decorated periodicity](decorated_periodicity.tex).
The Verso chapters pair the mathematical argument with declarations from the compiled library.

## Reproduce the proof and book

Install [Elan](https://github.com/leanprover/elan) and run these commands from a checkout.
The toolchain and dependency revisions are pinned.

```sh
lake exe cache get
lake build Xxoxxo Book
lake env lean scripts/Audit.lean
lake run versoMain Render.lean --output _out
python3 scripts/check_book.py _out/html-multi
python3 -m http.server --directory _out/html-multi 8000
```

Open `http://localhost:8000/` for the book. The audit checks transitive axiom dependencies
against `propext`, `Classical.choice`, and `Quot.sound`. The site check resolves local links,
checks anchors and assets, and parses every formula with the same KaTeX bundle used by the book.

Regenerate the checked-in finite certificates from the repository root.

```sh
python3 scripts/generate_certificate.py
python3 scripts/generate_affine_certificate.py
python3 scripts/generate_robust_certificate.py Original
```

The generators need Python 3.10 or later and its standard library. Lean checks the resulting
comparisons, sums, actual board moves and proposed follower values. The successful finite
strategies in the stock example are evaluated directly in Lean. GitHub Actions reproduces the
certificates, builds the proof, audits its axioms, and publishes the checked book to GitHub Pages.

## License

The code, certificate tools and data, and Verso book use the [Apache License 2.0](LICENSE).
