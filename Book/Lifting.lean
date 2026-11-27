/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual

open Verso.Genre Manual

#doc (Manual) "Why lift by two ups?" =>
%%%
tag := "lifting"
%%%

Suppose $`G=\{L\mid R\}` is a board value. Translating every member of $`L` and $`R`
by a game $`D` gives all the moves in the _board component_ of $`G+D`. A player can
also move in $`D`. To use the shift of option sets, we need to show that these extra
moves can be discarded.

Taking two six-cell steps gives us a particularly convenient $`D=2u`. It has the
presentation

$$`2u=\{\,0\mid u+*\,\}.`

# A shorter presentation of the same game

Directly adding $`\{0\mid *\}` to itself gives $`\{u\mid u+*\}`. Why may Left's option
change from $`u` to zero? After Left moves to $`u`, Right can answer by going to $`*`.
This reply satisfies $`*\le 2u`. Indeed $`*+*=0`, since the second player can answer a
move in one star by removing the other. In $`2u+*` Left can remove the star and leave a
positive game. Every opening move by Right leaves either $`2u` or $`u`, both positive.
So $`2u+*>0` and adding $`*` gives the claimed comparison.

More generally, if a Left move $`l` in $`G` admits a Right reply $`r\le G`, it can be
_bypassed_. Replace $`l` by all Left moves from $`r`, and call the result $`G'`. For
$`G'\le G`, a new Left option cannot be at least $`G`, since it would then be at least
its own parent $`r`. The shared options pass the test as before. For the opposite
comparison, first observe $`r\le G'`. Every Left option of $`r` occurs in $`G'`, and
a Right option of $`G'` below $`r` would also be a Right option of $`G` below $`G`.
Now the reply $`r\le G'` prevents $`G'\le l`, as required. In our case $`r=*` and its
only Left move is to zero. This gives the displayed presentation of $`2u`.

# Two witnesses absorb both extra moves

Let $`L+2u` mean the set of all $`l+2u` with $`l\in L`, and similarly for Right.
Using the shorter presentation, $`G+2u` has precisely those translated options and
two additional moves. Left can move in $`2u` to leave $`G`. Right can move there to
leave $`G+u+*`.

It therefore suffices to find a pair of board moves $`l\in L` and $`r\in R` with

$$`G\le l+2u,\qquad r+u\le G+*.`

Left can choose $`l+2u` instead of $`G`. Adding $`u` to the second inequality shows
that Right can choose $`r+2u` instead of $`G+u+*`. Domination now gives exactly the
identity we need,

$$`\{L+2u\mid R+2u\}=G+2u.`

For a concrete witness pair take the $`63`-cell word `xxo` repeated $`21` times,
worth $`11u`. Number the cells from zero. Left moves from cell 1 to cell 2, leaving
an isolated `x` and a 61-cell word worth $`10u`. Right moves from cell 2 to cell 1,
leaving `xo` and twenty whole blocks, worth $`*+10u`. The two tests reduce to
$`11u\le12u` and $`11u+*\le11u+*`. Only existence matters. The moves witnessing
the comparisons can differ from one endpoint type to the next.
