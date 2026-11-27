# The xxoxxo conjecture

In linear Clobber, two players capture adjacent stones on a path. Albert, Grossman, Nowakowski and Wolfe conjectured that a row of `t` copies of `xxo` has game value ⌈t/2⌉ · ↑. This repository develops a Lean proof and a Verso exposition of the stronger six-cell periodicity that explains the formula.

The [source manuscript](xxoxxo_proof.tex) gives the mathematical argument and its finite checks. The [original Clobber paper](https://sites.ualberta.ca/~hayward/papers/AGNW.pdf) states the result as Conjecture 3.3.

## Build

The project pins Lean, Mathlib, [CombinatorialGames](https://github.com/vihdzp/combinatorial-games) and [Verso](https://github.com/leanprover/verso). With Elan installed, run

```sh
lake exe cache get
lake build
```
