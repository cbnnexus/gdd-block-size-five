"""Reproduce blocks, check the printed proof tables and test the checker."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import unittest

from check import check
from generate import expand

ROOT = Path(__file__).resolve().parent
DATA = (ROOT / "blocks.txt").read_bytes()
ROWS = [list(map(int, s.split())) for s in (ROOT / "recipe.txt").read_text().splitlines()]


def differences(rows):
    lists = [[], [], []]
    for row in rows:
        for x, y in combinations(sorted(row), 2):
            if y >= 192:
                continue
            if x < 96 <= y:
                lists[2].append((y - 96 - x) % 96)
            else:
                lists[x // 96].append(min(y - x, 96 - y + x))
    return tuple(sorted(v) for v in lists)


def fields(line):
    return [[] if s == "-" else list(map(int, s.split()))
            for s in re.split(r"\s{2,}", line.strip())[1:]]


class TestWitness(unittest.TestCase):
    def test_expansion(self):
        check(DATA)
        rebuilt = "".join(" ".join(map(str, b)) + "\n" for b in expand(ROWS))
        self.assertEqual(rebuilt.encode(), DATA)

    def test_tables(self):
        proof = (ROOT / "PROOF.md").read_text(encoding="utf8")
        recipe, combined, details = re.findall(r"~~~text\n(.*?)\n~~~", proof, re.S)
        self.assertEqual([list(map(int, r.split())) for r in recipe.splitlines()],
                         [[i] + r for i, r in enumerate(ROWS, 1)])
        parts = [ROWS[1:6]] + [[r, [(p + 96) % 192 for p in r]] for r in ROWS[6:]]
        combined = combined.splitlines()[1:]
        self.assertEqual(len(parts), len(combined))
        for part, line in zip(parts, combined):
            w, c = fields(line)
            self.assertEqual(differences(part), (w, w, sorted(c + [96 - v for v in c])))
        self.assertEqual([list(differences([r])) for r in ROWS[1:6]],
                         [fields(s) for s in details.splitlines()[1:]])
        a, b, c = differences(sum(parts, []))
        self.assertEqual(a, b)
        self.assertEqual(a, [i for i in range(1, 48) if i != 32])
        self.assertEqual(c, [i for i in range(1, 96) if i != 48])

    def test_damage(self):
        lines = DATA.splitlines()
        tail = b"\n".join(lines[1:])
        for bad in [tail, DATA + b"\n", DATA + lines[0], DATA + b"x"]:
            with self.assertRaises(ValueError):
                check(bad)
        for line in [b"", b"0 48 96 144", b"0 48 96 144 192 193",
                     b"0 48 96 144 -1", b"0 48 96 144 195", b"00 48 96 144 192",
                     b"0 48 96 144 144", b"0 48 96 144 19x", b"0 32 96 144 192",
                     lines[1], b" ".join(reversed(lines[1].split()))]:
            with self.subTest(line=line), self.assertRaises(ValueError):
                check(line + b"\n" + tail)

    def test_damage_preserving_counts(self):
        lines = DATA.splitlines()
        lines[0] = b"1 48 96 144 192"
        lines[1] = b"0 49 97 145 192"
        changed = b"\n".join(lines)
        self.assertEqual(Counter(DATA.split()), Counter(changed.split()))
        with self.assertRaisesRegex(ValueError, "missing=6 repeated=6 excess=6 forbidden=0 bad_counts=0"):
            check(changed)


if __name__ == "__main__":
    unittest.main()
