#!/usr/bin/env python3
"""Propose the bounded certificates in affine_periodicity.tex.

The four batches use disjoint game and word identifiers. Each comparison
shard imports the preceding shard, so every rule refers to earlier proofs.
Lean validates the moves, sums, comparisons, and final claims.
"""

import argparse
from functools import cache
from itertools import islice, product
from pathlib import Path

from generate_certificate import Certificate, Games, fragments, ids_text, write_module

DESTINATION = Path(__file__).resolve().parents[1] / "Xxoxxo" / "Affine" / "Data"
NAMESPACE = "Xxoxxo.Affine.Data"
CORE = "Xxoxxo.Certificate"
BATCHES = {"Xxoo": 1, "Xxxxoo": 2, "Cycle": 3, "Xxxo": 4, "Decorated": 5, "Anchor": 6}
ID_SPAN = 1_000_000


def family(pattern, n, phase, left, right):
    interior = "".join(pattern[(phase + i) % len(pattern)] for i in range(n - 2))
    return left + interior + right


def endpoints(pattern, lengths):
    return product(lengths, range(len(pattern)), "xo", "xo")


class Batch:
    def __init__(self, name, *, offset=None, games=None):
        self.name = name
        self.offset = BATCHES[name] * ID_SPAN if offset is None else offset
        self.games = Games() if games is None else games
        self.proof = Certificate(self.games)
        self.instances = []
        self.proposals = {}

    def game_id(self, node):
        return self.offset + node if node else 0

    def add(self, a, b):
        result = self.games.add(a, b)
        self.proof.need_sum(a, b)
        return result

    def form(self, left, right):
        games = self.games
        raw = games.node(left, right)
        result = games.reduce(games.normalize_options(left, right))
        self.proof.need_equality(raw, result)
        return raw, result

    def compare(self, a, b):
        assert self.games.le(a, b), (a, b)
        self.proof.need_comparison(a, b)

    @cache
    def multiple(self, n):
        if n == 0:
            return 0
        return self.add(self.multiple(n - 1), self.games.up)

    def check_zero_period(self, pattern, threshold):
        period = len(pattern)
        games = self.games
        for n, phase, left, right in endpoints(pattern, range(threshold + period,
                                                              2 * (threshold + period))):
            longer = family(pattern, n, phase, left, right)
            shorter = family(pattern, n - period, phase, left, right)
            self.proof.need_equality(games.value(longer), games.value(shorter))
            self.instances.append(("z", n, phase, left, right, longer, shorter))

    def check_xxoo(self):
        games = self.games
        self.check_zero_period("xxoo", 6)
        down = games.node([games.star], [games.zero])
        for t in (1, 2):
            w = "xxoo" * t
            for tag, word, target in (("l", "o" + w, games.up),
                                      ("r", w + "x", down),
                                      ("b", "o" + w + "x", games.star)):
                self.proof.need_equality(games.value(word), target)
                self.instances.append((tag, t, word, target))

    def check_xxxxoo(self):
        games = self.games
        self.check_zero_period("xxxxoo", 43)
        target = self.add(games.up, games.star)
        for _ in range(3):
            target = games.node([games.zero], [target])
        for t in range(4, 9):
            w = "o" + "xxxxoo" * t
            self.proof.need_equality(games.value(w), target)
            self.instances.append(("j", t, w, target))

    def check_cycles(self):
        games = self.games
        four = self.multiple(4)
        tail = self.add(self.multiple(3), games.star)
        presentation = games.node([games.zero], [tail])
        self.proof.need_equality(four, presentation)
        self.instances.append(("p", presentation))
        for t in range(1, 18):
            lw = "x" + "xxo" * (t - 1) + "x"
            rw = "ox" if t == 1 else "oxo" + "xxo" * (t - 2) + "xx"
            left = games.value(lw)
            right = games.value(rw)
            raw, cut = self.form([left], [right])
            target = 0 if t == 2 else self.multiple((t + 1) // 2)
            self.proof.need_equality(cut, target)
            self.instances.append(("c", t, lw, rw, raw, cut))
            if t >= 10:
                self.compare(cut, self.add(left, four))
                self.compare(self.add(right, four), self.add(cut, tail))
                self.instances.append(("w", t, lw, rw, raw, cut))

    def check_xxxo(self):
        games = self.games
        increment = self.add(self.multiple(2), games.star)

        @cache
        def translate(n):
            return self.add(translate(n - 1), increment) if n else 0

        @cache
        def proposal(w):
            n = len(w)
            if n < 57:
                seed, steps = w, 0
            else:
                h = 49 + (n - 49) % 8
                seed, steps = w[:h - 1] + w[-1], (n - h) // 8
            result = self.add(games.value(seed), translate(steps))
            self.proposals[w] = seed, steps
            return result

        for n, phase, left, right in endpoints("xxxo", range(57, 114)):
            w = family("xxxo", n, phase, left, right)
            value = proposal(w)
            if n < 106:
                self.compare(value, games.value(w))
                self.instances.append(("i", n, phase, left, right, w))
                continue
            moves_l, moves_r = (tuple(fragments(w, player)) for player in "xo")
            opts_l, opts_r = ([self.add(proposal(a), proposal(b)) for a, b in moves]
                              for moves in (moves_l, moves_r))
            raw, cut = self.form(opts_l, opts_r)
            self.compare(value, cut)
            for i, option in enumerate(opts_l):
                shifted = games.add(option, increment)
                if games.le(cut, shifted):
                    self.compare(cut, self.add(option, increment))
                    break
            else:
                raise ValueError(f"missing Left witness for {w}")
            self.instances.append(("h", n, phase, left, right, w, raw, cut, i, moves_l, moves_r))

        for t in range(1, 15):
            n = t if t % 2 else t - 1
            with_star = t % 4 in (1, 2)
            target = self.add(self.multiple(n), games.star if with_star else 0)
            w = "xxxo" * t
            self.compare(target, games.value(w))
            self.instances.append(("t", t, w, n, int(with_star)))

    def check_decorated(self):
        games = self.games
        two = self.multiple(2)
        for n in range(34, 74):
            families = []
            for phase, left, right in product(range(2), "xo", "xo"):
                def single(m):
                    return left + family("xxo", m - 1, 2 * phase, left, right)
                families.append((1, phase, left, right, single(n), single(n - 6)))
            if n % 3 == 1:
                for left, right in product("xo", repeat=2):
                    w = left * 2 + "xxo" * ((n - 4) // 3) + right * 2
                    v = left * 2 + "xxo" * ((n - 10) // 3) + right * 2
                    families.append((2, 0, left, right, w, v))
            for count, phase, left, right, w, v in families:
                a, b = games.value(w), games.value(v)
                translated = self.add(b, games.up)
                self.proof.need_equality(a, translated)
                self.instances.append(("ds", count, n, phase, left, right, w, v))
                if not 62 <= n <= 67:
                    continue
                raw, _ = games.words[w]
                options_l, options_r = games.nodes[raw]
                star_sum = self.add(a, games.star)
                for i, option in enumerate(options_l):
                    target = games.add(option, two)
                    if games.le(a, target):
                        self.compare(a, self.add(option, two))
                        break
                else:
                    raise ValueError(f"missing Left witness for {w}")
                for j, option in enumerate(options_r):
                    target = games.add(option, games.up)
                    if games.le(target, star_sum):
                        self.compare(self.add(option, games.up), star_sum)
                        break
                else:
                    raise ValueError(f"missing Right witness for {w}")
                self.instances.append(("dw", count, n, phase, left, right, w, i, j))

        for t, left, right in product(range(24), "xo", "xo"):
            w = left * 2 + "xxo" * t + right * 2
            count = ((t + 1) // 2 if right == "x"
                     else 0 if left == "o" and t < 4 else t // 2)
            self.proof.need_equality(games.value(w), self.multiple(count))
            self.instances.append(("db", t, left, right, w, count))

        for t in (10, 12, 14):
            short = "x" + "xxo" * t + "xox"
            long = "x" + "xxo" * (t + 2) + "xox"
            a, b = self.add(games.value(short), games.up), games.value(long)
            self.compare(a, b)
            assert not games.le(b, a), t
            self.proof.need_comparison(b, a)
            self.instances.append(("dc", t, short, long))

    def check_anchor(self):
        games = self.games
        two = self.add(self.multiple(2), games.star)
        three = self.add(self.multiple(3), games.star)
        raw, a = self.form([two], [games.star, games.up])
        translated = self.add(a, games.up)
        for x, y in ((games.zero, a), (a, games.up), (a, three), (games.star, translated)):
            self.compare(x, y)
        for x, y in ((a, games.zero), (games.up, a), (a, two), (games.star, a)):
            assert not games.le(x, y), (x, y)
            self.proof.need_comparison(x, y)
        self.instances.append(("a", raw, a))

    def gather_words(self):
        games = self.games
        for w, (raw, result) in games.words.items():
            self.proof.need_equality(raw, result)
            for p in "xo":
                for a, b in fragments(w, p):
                    self.proof.need_sum(games.value(a), games.value(b))
        all_words = dict.fromkeys(games.words)
        all_words.update(dict.fromkeys(self.proposals))
        assert len(games.nodes) < ID_SPAN
        assert len(all_words) < ID_SPAN
        self.word_ids = {w: self.offset + i for i, w in enumerate(all_words)}

    def node_rows(self):
        for g in sorted(self.proof.nodes):
            if g:
                left, right = self.games.nodes[g]
                ls, rs = (ids_text(map(self.game_id, options)) for options in (left, right))
                yield f"{self.game_id(g)};{ls};{rs}"

    def comparison_rows(self):
        for (a, b), rule in self.proof.comparisons.items():
            yield f"{self.game_id(a)} {self.game_id(b)}{rule}"

    def sum_rows(self):
        for (a, b), (raw, result) in self.games.sums.items():
            if (a, b) in self.proof.sums:
                yield ids_text(map(self.game_id, (a, b, raw, result)))

    def move_ids(self, moves):
        return ids_text(self.word_ids[part] for pair in moves for part in pair)

    def word_rows(self):
        for w, (raw, result) in self.games.words.items():
            left, right = (self.move_ids(fragments(w, p)) for p in "xo")
            yield f"{self.word_ids[w]};{w};{self.game_id(raw)};{self.game_id(result)};{left};{right}"

    def proposal_rows(self):
        for w, (seed, steps) in self.proposals.items():
            yield f"{self.word_ids[w]};{w};{self.word_ids[seed]};{steps}"

    def instance_rows(self):
        for row in self.instances:
            tag, *args = row
            if tag == "z":
                n, p, l, r, longer, shorter = args
                yield f"{tag} {n} {p} {l} {r} {self.word_ids[longer]} {self.word_ids[shorter]}"
            elif tag in ("l", "r", "b", "j"):
                t, w, target = args
                yield f"{tag} {t} {self.word_ids[w]} {self.game_id(target)}"
            elif tag == "p":
                (target,) = args
                yield f"{tag} {self.game_id(target)}"
            elif tag in ("c", "w"):
                t, lw, rw, raw, cut = args
                yield (f"{tag} {t} {self.word_ids[lw]} {self.word_ids[rw]} "
                       f"{self.game_id(raw)} {self.game_id(cut)}")
            elif tag == "i":
                n, p, l, r, w = args
                yield f"{tag} {n} {p} {l} {r} {self.word_ids[w]}"
            elif tag == "h":
                n, p, l, r, w, raw, cut, i, left, right = args
                yield (f"{tag} {n} {p} {l} {r} {self.word_ids[w]} "
                       f"{self.game_id(raw)} {self.game_id(cut)} {i};"
                       f"{self.move_ids(left)};{self.move_ids(right)}")
            elif tag == "ds":
                count, n, p, l, r, long, short = args
                yield (f"{tag} {count} {n} {p} {l} {r} "
                       f"{self.word_ids[long]} {self.word_ids[short]}")
            elif tag == "dw":
                count, n, p, l, r, w, i, j = args
                yield f"{tag} {count} {n} {p} {l} {r} {self.word_ids[w]} {i} {j}"
            elif tag == "db":
                t, l, r, w, count = args
                yield f"{tag} {t} {l} {r} {self.word_ids[w]} {count}"
            elif tag == "dc":
                t, short, long = args
                yield f"{tag} {t} {self.word_ids[short]} {self.word_ids[long]}"
            elif tag == "a":
                yield ids_text(map(self.game_id, args))
            else:
                t, w, n, s = args
                yield f"{tag} {t} {self.word_ids[w]} {n} {s}"

    def write(self):
        if self.name == "Decorated":
            directory = DESTINATION.parents[1] / "Decorated" / "Data"
            prefix = "Xxoxxo.Decorated.Data"
        elif self.name == "Anchor":
            directory = DESTINATION.parents[1] / "Decorated" / "AnchorData"
            prefix = "Xxoxxo.Decorated.AnchorData"
        else:
            directory = DESTINATION / self.name
            prefix = f"{NAMESPACE}.{self.name}"
        directory.mkdir(parents=True, exist_ok=True)

        def emit(name, imports, command, rows, doc, chunk_size=3000, long_lines=False):
            write_module(name, imports, command, rows, chunk_size,
                         destination=directory, description=doc, long_lines=long_lines)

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
        previous = "Sums"
        if self.games.words:
            emit("Words", [f"public import {prefix}.Sums", "public import Xxoxxo.Board",
                           f"import all {CORE}.BoardReflection",
                           f"meta import {CORE}.BoardReflection"],
                 "game_certificate_words", self.word_rows(),
                 "Actual values of finite Clobber words.", chunk_size=100)
            previous = "Words"
        if self.name == "Xxxo":
            emit("Proposals", [f"public import {prefix}.Words",
                               "public import Xxoxxo.Affine.ProposalReflection",
                               "meta import Xxoxxo.Affine.ProposalReflection"],
                 f"affine_certificate_proposals {self.offset}", self.proposal_rows(),
                 "Evaluations of the affine proposal on boards and fragments.", chunk_size=100,
                 long_lines=True)
            previous = "Proposals"
        command, source = {
            "Xxxo": ("affine_certificate_xxxo", "Xxoxxo.Affine.ProposalReflection"),
            "Decorated": ("decorated_certificate", "Xxoxxo.Decorated.Reflection"),
            "Anchor": ("stock_certificate", "Xxoxxo.Decorated.AnchorReflection"),
        }.get(self.name, ("affine_certificate_small", "Xxoxxo.Affine.SmallReflection"))
        imports = [f"public import {prefix}.{previous}", f"public import {source}",
                   f"meta import {source}"]
        if self.name == "Xxxo":
            imports.append(f"import all {CORE}.BoardReflection")
        emit("Instances", imports,
             f"{command} {self.offset}", self.instance_rows(),
             "The closed bounded instances used in the affine-periodicity proofs.", chunk_size=80,
             long_lines=self.name == "Xxxo")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batches", nargs="*", metavar="BATCH",
                        help=f"select from {', '.join(BATCHES)}")
    args = parser.parse_args()
    for name in args.batches or BATCHES:
        if name not in BATCHES:
            parser.error(f"unknown certificate batch {name}")
        batch = Batch(name)
        getattr(batch, {"Xxoo": "check_xxoo", "Xxxxoo": "check_xxxxoo",
                        "Cycle": "check_cycles", "Xxxo": "check_xxxo",
                        "Decorated": "check_decorated", "Anchor": "check_anchor"}[name])()
        batch.gather_words()
        batch.write()
        print(f"{name}: {len(batch.proof.nodes)} nodes, {len(batch.proof.comparisons)} comparisons, "
              f"{len(batch.proof.sums)} sums, {len(batch.games.words)} words", flush=True)
        # The game search and proof planning caches are local to one batch.
        for method in (Games.le, Games.reduce, Games.add_ordered, Games.multiple, Games.value,
                       Certificate.comparison_cost, Batch.multiple):
            method.cache_clear()


if __name__ == "__main__":
    main()
