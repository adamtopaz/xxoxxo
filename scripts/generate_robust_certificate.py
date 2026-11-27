#!/usr/bin/env python3
"""Generate the exact finite data from robust_clobber.tex.

Every comparison, position, and follower test is validated by Lean.
The original reproof uses a separate batch whose path words stop at length 67.
"""

import argparse
from functools import cache
from itertools import islice, product
from pathlib import Path

from generate_affine_certificate import Batch, CORE, ID_SPAN, family
from generate_certificate import Games, fragments, ids_text, write_module

DESTINATION = Path(__file__).resolve().parents[1] / "Xxoxxo" / "Robust" / "Data"
NAMESPACE = "Xxoxxo.Robust.Data"


class RobustGames(Games):
    def __init__(self):
        super().__init__()
        self.negations = {}
        self.forks = {}

    @cache
    def negative(self, a):
        left, right = self.nodes[a]
        result = self.node(map(self.negative, right), map(self.negative, left))
        self.negations[a] = result
        return result

    @cache
    def fork(self, k, leaf, hub, stem):
        state = (k, leaf, hub, stem)

        def options(player):
            for f, w in fork_moves(*state, player):
                g = self.zero if f is None else self.fork(*f)
                yield self.add(g, self.value(w))

        left, right = (tuple(options(p)) for p in "xo")
        raw = self.node(left, right)
        result = self.reduce(self.normalize_options(left, right))
        self.forks[state] = raw, result
        return result

    def followers(self, root):
        pending, seen = [root], set()
        while pending:
            node = pending.pop()
            if node in seen:
                continue
            seen.add(node)
            left, right = self.nodes[node]
            pending.extend(left)
            pending.extend(right)
        return sorted(seen)


def fork_moves(k, leaf, hub, stem, player):
    if k and hub != leaf:
        if player == leaf:
            yield (k - 1, leaf, leaf, stem), ""
        if player == hub:
            yield None, stem
    if stem and hub != stem[0]:
        if player == hub:
            yield None, hub + stem[1:]
        if player == stem[0]:
            yield (k, leaf, player, ""), stem[1:]
    for a, b in fragments(stem, player):
        yield (k, leaf, hub, a), b


class RobustBatch(Batch):
    def __init__(self, name, offset):
        super().__init__(name, offset=offset, games=RobustGames())
        self.trees = set()
        self.touch_pairs = {}
        self.minimal_touches = set()
        self.needed_negations = set()

    def negative(self, a):
        g = self.games
        result = g.negative(a)
        if a not in self.needed_negations:
            self.needed_negations.add(a)
            self.proof.need_node(a)
            self.proof.need_node(result)
            for side in g.nodes[a]:
                for child in side:
                    self.negative(child)
        return result

    def positive(self, a):
        self.compare(0, a)
        assert not self.games.le(a, 0), a
        self.proof.need_comparison(a, 0)

    def lower_representatives(self, values):
        """Choose a minimal game below each value in a finite option set."""
        values = sorted(set(values))
        order = self.games.le
        minimal = [a for a in values if not any(
            order(b, a) and (b < a or not order(a, b)) for b in values)]
        return {a: next(b for b in minimal if order(b, a)) for a in values}

    def original(self):
        g = self.games
        four = self.multiple(4)
        for n, s, l, r in product(range(34, 68), range(3), "xo", "xo"):
            w, v = (family("xxo", m, s, l, r) for m in (n, n - 6))
            a, b = g.value(w), g.value(v)
            self.proof.need_equality(a, self.add(b, g.up))
            self.instances.append(("s", n, s, l, r, w, v))
            if n < 62:
                continue
            neg = self.negative(a)
            descendants = g.followers(neg)
            self.trees.update(descendants)
            L, R = g.nodes[g.words[w][0]]
            assert L, w
            for q, p in self.lower_representatives(L + R).items():
                for f, e in self.lower_representatives(descendants).items():
                    if (q, f) in self.touch_pairs:
                        continue
                    self.touch_pairs[q, f] = (p, e)
                    self.compare(p, q)
                    self.compare(e, f)
                    if (p, e) not in self.minimal_touches:
                        self.minimal_touches.add((p, e))
                        z = self.add(self.add(p, e), four)
                        self.positive(z)
                        self.positive(self.add(z, g.star))
            self.instances.append(("h", n, s, l, r, w, neg))
            for m in range(1, 5):
                shift = self.multiple(m)
                left = [self.add(q, shift) for q in L]
                right = [self.add(q, shift) for q in R]
                raw, result = self.form(left, right)
                self.proof.need_equality(result, self.add(a, shift))
                self.instances.append(("t", n, s, l, r, w, m, raw, result))

        for t in range(12):
            w = "xxo" * t
            self.proof.need_equality(g.value(w), self.multiple((t + 1) // 2))
            self.instances.append(("b", t, w))

        for n, s, l, r in product(range(2, 34), range(3), "xo", "xo"):
            w = family("xxo", n, s, l, r)
            a, c = g.value(w), self.multiple(n // 6)
            self.compare(c, self.add(a, four))
            self.compare(a, self.add(c, four))
            self.instances.append(("r", n, s, l, r, w))
        assert max(map(len, g.words)) <= 67

    def fork(self):
        g = self.games
        two = self.multiple(2)
        for n, h, e in product(range(34, 74), "xo", "xo"):
            a, b = (self.fork_state(m, h, e) for m in (n, n - 6))
            ga, gb = g.fork(*a), g.fork(*b)
            self.proof.need_equality(ga, self.add(gb, g.up))
            self.instances.append(("s", n, h, e, a, b))
            if not 62 <= n <= 67:
                continue
            left, right = g.nodes[g.forks[a][0]]
            for i, option in enumerate(left):
                target = g.add(option, two)
                if g.le(ga, target):
                    self.compare(ga, self.add(option, two))
                    break
            else:
                raise ValueError(f"missing fork Left witness {a}")
            ga_star = self.add(ga, g.star)
            for j, option in enumerate(right):
                shifted = g.add(option, g.up)
                if g.le(shifted, ga_star):
                    self.compare(self.add(option, g.up), ga_star)
                    break
            else:
                raise ValueError(f"missing fork Right witness {a}")
            self.instances.append(("w", n, h, e, a, i, j))
        for t in range(24):
            a = (2, "x", "x", "oxx" * t)
            self.proof.need_equality(g.fork(*a), self.multiple((t + 1) // 2))
            self.instances.append(("b", t, a))
        for t in range(12):
            w = "xx" + "oxx" * t
            self.proof.need_equality(g.value(w), self.multiple((t + 1) // 2))
            self.instances.append(("p", t, w))
        for state, (raw, result) in g.forks.items():
            self.proof.need_equality(raw, result)
            for p in "xo":
                for f, w in fork_moves(*state, p):
                    left = g.zero if f is None else g.fork(*f)
                    self.proof.need_sum(left, g.value(w))
        self.fork_ids = {f: self.offset + i for i, f in enumerate(g.forks)}

    @staticmethod
    def fork_state(n, hub, end):
        stem = "".join("xxo"[(2 + i) % 3] for i in range(n - 4)) + end
        return 2, "x", hub, stem

    def negation_rows(self):
        for a, b in self.games.negations.items():
            if a in self.needed_negations:
                yield ids_text(map(self.game_id, (a, b)))

    def tree_rows(self):
        yield from (str(self.game_id(v)) for v in sorted(self.trees))

    def touch_rows(self):
        for q, f in sorted(self.minimal_touches):
            yield f"p {ids_text(map(self.game_id, (q, f)))}"
        for (q, f), minima in sorted(self.touch_pairs.items()):
            yield f"w {ids_text(map(self.game_id, (q, f, *minima)))}"

    def fork_rows(self):
        def move_ids(moves):
            ids = ((0 if f is None else self.fork_ids[f], self.word_ids[w]) for f, w in moves)
            return ids_text(x for pair in ids for x in pair)

        for f, (raw, result) in self.games.forks.items():
            k, leaf, hub, stem = f
            left, right = (move_ids(fork_moves(*f, p)) for p in "xo")
            yield f"{self.fork_ids[f]};{k};{leaf};{hub};{stem};{self.game_id(raw)};{self.game_id(result)};{left};{right}"

    def original_rows(self):
        for row in self.instances:
            if row[0] == "b":
                tag, t, w = row
                yield f"{tag} {t} {self.word_ids[w]}"
                continue
            tag, n, s, l, r, w, *extra = row
            suffix = ""
            if tag == "s":
                suffix = f" {self.word_ids[extra[0]]}"
            elif tag == "h":
                suffix = f" {self.game_id(extra[0])}"
            elif tag == "t":
                m, raw, result = extra
                suffix = f" {m} {self.game_id(raw)} {self.game_id(result)}"
            yield f"{tag} {n} {s} {l} {r} {self.word_ids[w]}{suffix}"

    def fork_instances(self):
        for row in self.instances:
            if row[0] == "b":
                tag, t, f = row
                yield f"{tag} {t} {self.fork_ids[f]}"
                continue
            if row[0] == "p":
                tag, t, word = row
                yield f"{tag} {t} {self.word_ids[word]}"
                continue
            tag, n, h, e, f, *extra = row
            tail = [self.fork_ids[extra[0]]] if tag == "s" else extra
            yield f"{tag} {n} {h} {e} {self.fork_ids[f]} {ids_text(tail)}"

    def write(self):
        directory = DESTINATION / self.name
        directory.mkdir(parents=True, exist_ok=True)
        prefix = f"{NAMESPACE}.{self.name}"

        def emit(name, imports, command, rows, desc, chunk_size=3000, long_lines=False):
            write_module(name, imports, command, rows, chunk_size, destination=directory,
                         description=desc, long_lines=long_lines)

        reflection = f"meta import {CORE}.Reflection"
        emit("Nodes", [f"public import {CORE}.Kernel", reflection],
             "game_certificate_nodes", self.node_rows(), "Finite game option lists.")
        previous = "Nodes"
        rows = iter(self.comparison_rows())
        shard = 0
        while chunk := list(islice(rows, 70_000)):
            name = f"Comparisons{shard:02d}"
            emit(name, [f"public import {prefix}.{previous}", reflection],
                 "game_certificate_comparisons", chunk, "A shard of Conway comparisons.")
            previous = name
            shard += 1
        emit("Sums", [f"public import {prefix}.{previous}", reflection],
             "game_certificate_sums", self.sum_rows(), "Disjunctive sum certificates.")
        emit("Words", [f"public import {prefix}.Sums", "public import Xxoxxo.Board",
                       f"import all {CORE}.BoardReflection", f"meta import {CORE}.BoardReflection"],
             "game_certificate_words", self.word_rows(), "Actual values of finite Clobber words.",
             chunk_size=100)
        if self.name == "Original":
            source = "Xxoxxo.Robust.OriginalReflection"
            emit("Followers", [f"public import {prefix}.Words", f"public import {source}",
                               f"meta import {source}"],
                 f"robust_certificate_followers {self.offset}", self.follower_rows(),
                 "Negative presentations and positive exits from their followers.", chunk_size=150)
            emit("Instances", [f"public import {prefix}.Followers", f"meta import {source}"],
                 f"robust_certificate_original {self.offset}", self.original_rows(),
                 "The closed tests used in the length-67 reproof.", chunk_size=80)
        else:
            source = "Xxoxxo.Robust.ForkReflection"
            emit("Forks", [f"public import {prefix}.Words", f"public import {source}",
                           f"meta import {source}"],
                 "robust_certificate_forks", self.fork_rows(), "Finite fork values.",
                 chunk_size=80, long_lines=True)
            emit("Instances", [f"public import {prefix}.Forks", f"meta import {source}"],
                 f"robust_certificate_fork {self.offset}", self.fork_instances(),
                 "The closed shift, witness, and base instances for the fork.", chunk_size=80)

    def follower_rows(self):
        for row in self.negation_rows():
            yield f"n {row}"
        for row in self.tree_rows():
            yield f"g {row}"
        yield from self.touch_rows()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batches", nargs="*")
    args = parser.parse_args()
    for name in args.batches or ["Original", "Fork"]:
        if name not in ("Original", "Fork"):
            parser.error(f"unknown robust certificate batch {name}")
        batch = RobustBatch(name, (7 if name == "Original" else 8) * ID_SPAN)
        (batch.original if name == "Original" else batch.fork)()
        batch.gather_words()
        batch.write()
        c = batch.proof
        print(f"{name}: {len(c.nodes)} nodes, {len(c.comparisons)} comparisons, "
              f"{len(c.sums)} sums, {len(batch.games.words)} words, "
              f"{len(batch.trees)} game forms, {len(batch.touch_pairs)} follower pairs, "
              f"{len(batch.games.forks)} forks", flush=True)
        for method in (Games.le, Games.reduce, Games.add_ordered, Games.value, Batch.multiple,
                       RobustGames.negative, RobustGames.fork, type(c).comparison_cost):
            method.cache_clear()


if __name__ == "__main__":
    main()
