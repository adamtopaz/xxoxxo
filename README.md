# Robust Clobber and periodic games

**[Read the research exposition and Lean proof companion](https://adamtopaz.github.io/xxoxxo/)**

## Main results

* **Original conjecture.** A path of `t` copies of `xxo` is worth ⌊(t + 1)/2⌋ copies of ↑.
  The four-touch proof derives this from boards through 67 cells. The original proof is also
  included. [Four-touch theorem](Xxoxxo/Robust/Original.lean) · [Original proof](Xxoxxo/Conjecture.lean)
* **Effective stabilization.** Translate a cut's options by `nD` and subtract `nD` from the
  resulting game. For a positive increment with options in a finite subgroup with
  follower-closed short presentations, both outcomes against any short probe eventually
  stabilize. Finite Boolean rows give a cutoff. [Stabilization theorem](Xxoxxo/Robust/TorsionSubgroup.lean)
* **Graph-edit stability.** Start with clean periodic paths satisfying two-sided length
  estimates. Changing colors and adding edges changes their sum by at most `Cr` ups in
  either direction, where `r` counts neighborhoods of the edits. On an `xxo` path the
  bound is `330k` ups for `k` recolorings. [Network theorem](Xxoxxo/Robust/PathNetworks.lean) · [Path bound](Xxoxxo/Robust/XXOStability.lean)

The original statement is Conjecture 3.3 of Albert, Grossman, Nowakowski and Wolfe.
[*An Introduction to Clobber*](https://sites.ualberta.ca/~hayward/papers/AGNW.pdf)

## Verify the main theorems with Comparator

Read the three statements in [Challenge.lean](Challenge.lean). This standalone file imports
only upstream libraries. It specifies the board, legal capture, winning flags, periodic
reference paths, and edit charge. The three proof holes identify Comparator’s targets.
[MainResults.lean](Xxoxxo/MainResults.lean) proves them using the library.

On Linux, install Elan and Bubblewrap and run the following in a checkout.

```sh
lake exe cache get
lake comparator
```

Comparator checks the statements and their definitions, audits transitive axioms, and
replays the solution proofs in Lean’s kernel. The configuration permits only
`propext`, `Quot.sound` and `Classical.choice`. [Verification configuration](comparator.json)

## Using the library

```lean
import Xxoxxo
open Xxoxxo

#check MainResults.original_xxo
#check MainResults.short_torsion_translation_stabilization
#check MainResults.periodic_network_edit_bound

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
python3 scripts/generate_robust_certificate.py
```

To compare a clean regeneration against every checked-in file, run
`python3 scripts/check_certificate_reproduction.py`.

The generators need Python 3.10 or later and its standard library. Lean checks the resulting
comparisons, sums, actual board moves and proposed follower values. The successful finite
strategies in the stock example are evaluated directly in Lean. GitHub Actions reproduces the
certificates, builds the proof, audits its axioms, and publishes the checked book to GitHub Pages.

## License

The code, certificate tools and data, and Verso book use the [Apache License 2.0](LICENSE).
