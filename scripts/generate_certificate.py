#!/usr/bin/env python3
"""Generate the finite Clobber certificates checked by Lean.

The evaluator follows the appendix of xxoxxo_proof.tex and uses its reductions
to find small game presentations. Lean checks each proposed equality using
explicit proof witnesses for Conway's comparison.
"""

from functools import cache
from itertools import islice, product
from pathlib import Path

NAMESPACE = "Xxoxxo.Certificate"
DESTINATION = Path(__file__).resolve().parents[1] / "Xxoxxo" / "Certificate"
COPYRIGHT_HEADER = """\
/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/"""

MODULE_DOCS = {
    "Nodes": "Each row gives a game index followed by its Left and Right option lists.",
    "Comparisons": (
        "A pair of game indices certifies a positive comparison.\n"
        "A suffix gives the side and position of an option that refutes the comparison."
    ),
    "Sums": "Each row gives two summands, their unreduced sum, and the proposed result.",
    "Words": "Each row gives a word, its game values, and its Left and Right fragment pairs.",
    "Instances": "These rows name every shift, witness, and base instance used in the proof.",
}


def ids_text(ids):
    return " ".join(map(str, ids))


class Games:
    def __init__(self):
        self.nodes = []
        self.node_ids = {}
        self.sums = {}
        self.words = {}
        self.zero = self.node((), ())
        self.star = self.node((self.zero,), (self.zero,))
        self.up = self.node((self.zero,), (self.star,))

    def node(self, left, right):
        options = (tuple(left), tuple(right))
        if options not in self.node_ids:
            self.node_ids[options] = len(self.nodes)
            self.nodes.append(options)
        return self.node_ids[options]

    @cache
    def le(self, a, b):
        if a == b:
            return True
        return (not any(self.le(b, x) for x in self.nodes[a][0])
                and not any(self.le(x, a) for x in self.nodes[b][1]))

    def normalize_options(self, left, right):
        return self.node(sorted(set(left)), sorted(set(right)))

    @cache
    def reduce(self, node):
        left, right = self.nodes[node]

        def dominates(better, worse, reversed_order):
            a, b = (better, worse) if reversed_order else (worse, better)
            return self.le(a, b) and (better < worse or not self.le(b, a))

        new_left = tuple(x for x in left
                         if not any(dominates(y, x, False) for y in left))
        new_right = tuple(x for x in right
                          if not any(dominates(y, x, True) for y in right))
        dominated = self.node(new_left, new_right)
        if dominated != node:
            return self.reduce(dominated)

        for x in left:
            for y in self.nodes[x][1]:
                if self.le(y, node):
                    replacement = [z for z in left if z != x] + list(self.nodes[y][0])
                    return self.reduce(self.normalize_options(replacement, right))
        for x in right:
            for y in self.nodes[x][0]:
                if self.le(node, y):
                    replacement = [z for z in right if z != x] + list(self.nodes[y][1])
                    return self.reduce(self.normalize_options(left, replacement))
        return node

    def add(self, a, b):
        return self.add_ordered(min(a, b), max(a, b))

    @cache
    def add_ordered(self, a, b):
        if a == self.zero:
            return b

        def sum_options(player):
            return ([self.add(x, b) for x in self.nodes[a][player]]
                    + [self.add(a, x) for x in self.nodes[b][player]])

        left, right = sum_options(0), sum_options(1)
        raw = self.node(left, right)
        result = self.reduce(self.normalize_options(left, right))
        self.sums[a, b] = raw, result
        return result

    @cache
    def multiple(self, n):
        if n == 0:
            return self.zero
        return self.add(self.multiple(n - 1), self.up)

    @cache
    def value(self, word):
        left, right = (tuple(fragments(word, p)) for p in "xo")

        def option_values(moves):
            return [self.add(self.value(a), self.value(b)) for a, b in moves]

        left_values, right_values = option_values(left), option_values(right)
        raw = self.node(left_values, right_values)
        result = self.reduce(self.normalize_options(left_values, right_values))
        self.words[word] = raw, result
        return result


def fragments(word, player):
    for i, color in enumerate(word):
        if color != player:
            continue
        if i > 0 and word[i - 1] != color:
            yield word[:i - 1] + color, word[i + 1:]
        if i + 1 < len(word) and word[i + 1] != color:
            yield word[:i], color + word[i + 2:]


def family(n, phase, left, right):
    return left + "".join("xxo"[(phase + j) % 3] for j in range(n - 2)) + right


class Certificate:
    def __init__(self, games):
        self.games = games
        self.nodes = set()
        self.comparisons = {}
        self.sums = set()

    def need_node(self, index):
        if index in self.nodes:
            return
        self.nodes.add(index)
        for options in self.games.nodes[index]:
            for option in options:
                self.need_node(option)

    def refutations(self, a, b):
        for side, options in (("l", self.games.nodes[a][0]), ("r", self.games.nodes[b][1])):
            for i, option in enumerate(options):
                x, y = (b, option) if side == "l" else (option, a)
                if self.games.le(x, y):
                    yield x, y, side, i

    @cache
    def comparison_cost(self, a, b):
        if a == b:
            return 0
        if self.games.le(a, b):
            return (1 + sum(self.comparison_cost(b, x) for x in self.games.nodes[a][0])
                    + sum(self.comparison_cost(x, a) for x in self.games.nodes[b][1]))
        return 1 + min(self.comparison_cost(x, y) for x, y, _, _ in self.refutations(a, b))

    def need_comparison(self, a, b):
        self.need_node(a)
        self.need_node(b)
        if a == b or (a, b) in self.comparisons:
            return
        if self.games.le(a, b):
            for x in self.games.nodes[a][0]:
                self.need_comparison(b, x)
            for x in self.games.nodes[b][1]:
                self.need_comparison(x, a)
            self.comparisons[a, b] = ""
        else:
            def cost(candidate):
                x, y, _, _ = candidate
                return -1 if (x, y) in self.comparisons else self.comparison_cost(x, y)

            x, y, side, i = min(self.refutations(a, b), key=cost)
            self.need_comparison(x, y)
            self.comparisons[a, b] = f" {side} {i}"

    def need_equality(self, a, b):
        assert self.games.le(a, b) and self.games.le(b, a), (a, b)
        self.need_comparison(a, b)
        self.need_comparison(b, a)

    def need_sum(self, a, b):
        a, b = min(a, b), max(a, b)
        if a == self.games.zero or (a, b) in self.sums:
            self.need_node(a)
            self.need_node(b)
            return
        self.sums.add((a, b))
        self.need_node(a)
        self.need_node(b)
        raw, result = self.games.sums[a, b]
        self.need_equality(raw, result)
        for p in range(2):
            for x in self.games.nodes[a][p]:
                self.need_sum(x, b)
            for x in self.games.nodes[b][p]:
                self.need_sum(a, x)

    def cases(self):
        games = self.games
        shifts, witnesses, bases = [], [], []
        for n in range(34, 74):
            for phase, left, right in product(range(3), "xo", "xo"):
                ends = (phase, left, right)
                word = family(n, *ends)
                shorter = family(n - 6, *ends)
                a, b = games.value(word), games.value(shorter)
                translated = games.add(b, games.up)
                self.need_sum(b, games.up)
                self.need_equality(a, translated)
                shifts.append((n, *ends, word, shorter))
                if 62 <= n <= 67:
                    plus_two = games.multiple(2)
                    plus_star = games.add(a, games.star)
                    self.need_sum(a, games.star)
                    raw, _ = games.words[word]
                    left_options, right_options = games.nodes[raw]
                    for i, option in enumerate(left_options):
                        translated = games.add(option, plus_two)
                        if games.le(a, translated):
                            self.need_sum(option, plus_two)
                            self.need_comparison(a, translated)
                            break
                    else:
                        raise ValueError(f"missing Left witness for {word}")
                    for j, option in enumerate(right_options):
                        translated = games.add(option, games.up)
                        if games.le(translated, plus_star):
                            self.need_sum(option, games.up)
                            self.need_comparison(translated, plus_star)
                            break
                    else:
                        raise ValueError(f"missing Right witness for {word}")
                    witnesses.append((n, *ends, word, i, j))

        for t in range(25):
            word = "xxo" * t
            multiple = games.multiple((t + 1) // 2)
            self.need_equality(games.value(word), multiple)
            bases.append((t, word))

        for n in range(1, 13):
            self.need_sum(games.multiple(n - 1), games.up)

        for word, (raw, result) in games.words.items():
            self.need_equality(raw, result)
            for player in "xo":
                for a, b in fragments(word, player):
                    self.need_sum(games.value(a), games.value(b))

        return shifts, witnesses, bases

    def node_rows(self):
        for index in sorted(self.nodes):
            if index > 2:
                left, right = self.games.nodes[index]
                yield f"{index};{ids_text(left)};{ids_text(right)}"

    def comparison_rows(self):
        for (a, b), suffix in self.comparisons.items():
            yield f"{a} {b}{suffix}"

    def sum_rows(self):
        for (a, b), (raw, result) in self.games.sums.items():
            if (a, b) in self.sums:
                yield f"{a} {b} {raw} {result}"

    def word_rows(self, word_ids):
        for word, (raw, result) in self.games.words.items():
            left, right = (ids_text(word_ids[part] for pair in fragments(word, p) for part in pair)
                           for p in "xo")
            yield f"{word_ids[word]};{word};{raw};{result};{left};{right}"


def case_rows(cases, word_ids):
    shifts, witnesses, bases = cases
    for n in range(1, 13):
        yield f"m {n}"
    for n, phase, left, right, long, short in shifts:
        yield f"s {n} {phase} {left} {right} {word_ids[long]} {word_ids[short]}"
    for n, phase, left, right, word, i, j in witnesses:
        yield f"w {n} {phase} {left} {right} {word_ids[word]} {i} {j}"
    for t, word in bases:
        yield f"b {t} {word_ids[word]}"


def chunks(rows, count):
    rows = iter(rows)
    while chunk := list(islice(rows, count)):
        yield "\n".join(chunk)


def write_module(name, imports, command, rows, chunk_size=3000, *,
                 destination=DESTINATION, description=None, long_lines=False):
    header = "module\n\n" + "\n".join(imports)
    description = MODULE_DOCS[name] if description is None else description
    docs = f"/-!\n# {name} certificate data\n\n{description}\n\n"
    docs += "Generated by `scripts/generate_certificate.py`.\n-/"
    options = ("set_option Elab.async false in\nset_option maxRecDepth 4096 in\n"
               "set_option maxHeartbeats 0 in\n"
               "-- Each chunk submits many individual proof terms to the kernel.")
    width = (["set_option linter.style.longLine false"]
             if long_lines or name in ("Nodes", "Words") else [])
    commands = [f'{options}\n{command} r#"\n{chunk}\n"#' for chunk in chunks(rows, chunk_size)]
    pieces = [COPYRIGHT_HEADER, header, docs, "public section", *width, *commands]
    path = destination / f"{name}.lean"
    contents = "\n\n".join(pieces) + "\n"
    if not path.exists() or path.read_text(encoding="utf-8") != contents:
        path.write_text(contents, encoding="utf-8")


def main():
    certificate = Certificate(Games())
    cases = certificate.cases()
    word_ids = {word: i for i, word in enumerate(certificate.games.words)}
    reflection = f"meta import {NAMESPACE}.Reflection"
    write_module("Nodes", [f"public import {NAMESPACE}.Kernel", reflection],
                 "game_certificate_nodes", certificate.node_rows())
    write_module("Comparisons", [f"public import {NAMESPACE}.Nodes", reflection],
                 "game_certificate_comparisons", certificate.comparison_rows())
    write_module("Sums", [f"public import {NAMESPACE}.Comparisons", reflection],
                 "game_certificate_sums", certificate.sum_rows())
    write_module("Words", [f"public import {NAMESPACE}.Sums", "public import Xxoxxo.Board",
                           f"import all {NAMESPACE}.BoardReflection",
                           f"meta import {NAMESPACE}.BoardReflection"],
                 "game_certificate_words", certificate.word_rows(word_ids), chunk_size=100)
    write_module("Instances", [f"public import {NAMESPACE}.Words",
                               f"public import {NAMESPACE}.Cases",
                               f"meta import {NAMESPACE}.Cases"],
                 "game_certificate_cases", case_rows(cases, word_ids))
    print(f"{len(certificate.nodes)} nodes, {len(certificate.comparisons)} comparison proofs, "
          f"{len(certificate.sums)} sums, {len(certificate.games.words)} words")


if __name__ == "__main__":
    main()
