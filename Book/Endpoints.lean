/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Book.Diagram
import Xxoxxo.Board

open Verso.Genre Manual InlineLean
open Book Xxoxxo

#doc (Manual) "Endpoint types and capture geometry" =>
%%%
tag := "endpoints"
file := "Twelve-types-of-fragment"
%%%

# The endpoint theorem

Let $`p(i)` be periodic modulo three with $`p(0)=p(1)=\mathtt{x}` and
$`p(2)=\mathtt{o}`. For $`n\ge2` and type $`\tau=(s,a,b)`, define $`W_n^\tau` by
the endpoint colors $`a,b` and the interior colors $`p(s+i-1)` at indices
$`1\le i\le n-2`. There are twelve type labels, with some coincident words
at small lengths. For $`n\ge4`, the first two interior colors
determine the phase. For example, $`W_6^{1,\mathtt{x},\mathtt{o}}=\mathtt{xxoxxo}`.
The empty and singleton words have value zero. In Lean, {name}`Xxoxxo.family`
constructs the word from its length and {name}`Xxoxxo.Ends`.

```lean
example : family 6 ⟨1, .x, .o⟩ = repeatXXO 2 := rfl
```

Write $`g_n^\tau=\operatorname{val}(W_n^\tau)`. The endpoint theorem asserts

$$`g_{n+6}^\tau=g_n^\tau+u\qquad(n\ge28,\ \text{all }\tau).`

To prove it, assign $`C(W_n^\tau)=g_n^\tau` below length $`28`. For
$`n\ge28`, write $`n=h+6j` with $`28\le h\le33` and assign
$`C(W_n^\tau)=g_h^\tau+ju`. The assignment gains one $`u` after each six-cell
extension from length $`28`. Define $`\mathcal O_P(n,\tau)` to contain the sums
$`C(V)+C(Z)` for the legal captures of player $`P` with fragments $`V,Z`.

# Option translation

*Lemma.* For either player and all $`n\ge62`,
$$`\mathcal O_P(n+6,\tau)=\{q+u:q\in\mathcal O_P(n,\tau)\}.`

*Proof.* Put $`l=i` and $`r=n-1-i`, where $`i` is the source of a capture. A
leftward capture changes the last cell of the left fragment. A rightward capture
changes the first cell of the right fragment. In both cases the left interior
has phase $`s`, and the right interior has phase $`s+i+1\bmod3`. The endpoint
colors come from the surviving outer cells, the neighbors of the source, and
the moving stone. The two fragments are again endpoint-family words, including
the cases of length zero or one. The checked decomposition is
{name}`Xxoxxo.mem_family_fragments`.

To grow the left fragment, replace $`(n,i)` by $`(n+6,i+6)`. To grow the
right fragment, replace it by $`(n+6,i)`. Keep the direction in either case.
On the unchanged side every relevant distance to its outer endpoint is the
same. On the grown side the source and target are away from the outer endpoint
as soon as the shorter fragment has at least two cells. Index changes
are multiples of three, so the relevant colors, the direction and the
fragment types agree. The lemmas {name}`Xxoxxo.family_grow_left` and
{name}`Xxoxxo.family_grow_right` prove these assertions for the source, the
target, and the two new endpoint descriptions.

With phase $`1` and endpoints $`\mathtt{x},\mathtt{o}`, the source at index
$`31` on a length-$`62` word can capture to index $`32`. Its fragments have
lengths $`31` and $`30`. Either fragment can grow.

:::resizedCapture
:::

Since $`l+r=n-1\ge61`, at least one fragment has length at least $`28`.
Growing it translates its assigned value by $`u` and leaves the other summand
fixed. Conversely, the two fragment lengths in the longer board sum to
$`n+5\ge67`. One has length at least $`34` and can be shortened by six.
The result is a legal capture on the shorter board, and its option value
increases by $`u` when the fragment is restored. This proves both inclusions.
{name}`Xxoxxo.optionValues_family_shift` expresses the equality in terms of
membership, so several moves may yield the same option value.
