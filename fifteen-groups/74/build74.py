"""Build and check an index-one 5-GDD of type 74^15. Python 3.10+."""
from __future__ import annotations

from array import array
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path



if not __debug__:
    raise RuntimeError("Run without -O")

SEEDS = [
    [0, 25, 50, 51, 53, 57, 67],
    [7, 20, 26, 50, 55],
    [17, 27, 32, 50, 62],
    [1, 21, 30, 42, 50],
    [6, 9, 13, 23, 50],
    [4, 10, 36, 37, 50],
    [3, 19, 39, 41, 50],
    [31, 34, 38, 48, 50],
    [11, 12, 29, 35, 50],
    [14, 16, 28, 44, 50]
]


def build_master():
    pbd = [sorted(25*(x//25) + (x+s)%25 for x in row)
           for row in SEEDS for s in range(25)]
    verify_local(75, pbd, lambda x, y: True, sizes=(5, 7))
    groups = [b[:-1] for b in pbd if 74 in b]
    lines = [b for b in pbd if 74 not in b]
    assert sorted(x for b in groups for x in b) == list(range(74))
    assert Counter(map(len, groups)) == {4: 11, 6: 5}
    assert Counter(map(len, lines)) == {5: 214, 7: 20}
    label = {x: i for i, group in enumerate(groups) for x in group}
    verify_local(74, lines, lambda x,y: label[x] != label[y], sizes=(5, 7))
    return groups, lines


def grid5() -> list[tuple[int, ...]]:
    """5-MGDD of type 15^5 (210 blocks) from a (15,5,1) difference matrix over Z_15."""
    d = [
        [0] * 14,
        list(range(1, 15)),
        [2, 5, 7, 9, 12, 4, 1, 14, 11, 3, 6, 8, 10, 13],
        [6, 3, 14, 10, 7, 13, 4, 11, 2, 8, 5, 1, 12, 9],
        [10, 6, 1, 11, 2, 7, 12, 3, 8, 13, 4, 14, 9, 5],
    ]
    return [tuple(15 * i + (x + t) % 15 for i, x in enumerate(c)) for c in zip(*d) for t in range(15)]


def grid7() -> list[tuple[int, ...]]:
    """5-MGDD of type 15^7 (441 blocks) from 7 starters under the order-63 action."""
    starters = [
        (0, 20, 37, 78, 100),
        (0, 16, 41, 69, 89),
        (0, 17, 53, 71, 81),
        (0, 18, 72, 80, 96),
        (0, 28, 35, 49, 104),
        (0, 23, 43, 85, 99),
        (0, 27, 40, 74, 94),
    ]
    blocks: list[tuple[int, ...]] = []
    for s, i, t in product(range(7), range(3), range(3)):
        mult = 1 << i
        for row in starters:
            blk = []
            for x in row:
                r, y = divmod(x, 15)
                a, b = divmod(y, 3)
                na = (a + i) % 3 if a < 3 else a
                blk.append(15 * ((r * mult + s) % 7) + 3 * na + (b + t) % 3)
            blocks.append(tuple(blk))
    return blocks


def fill6() -> list[tuple[int, ...]]:
    """5-GDD of type 6^15 (378 blocks) from Forbes (2023), Theorem 2.1."""
    full = [
        (80, 41, 45, 18, 25),
        (0, 1, 41, 67, 88),
        (0, 21, 29, 63, 73),
        (0, 14, 39, 40, 71),
        (0, 5, 34, 81, 83),
        (0, 4, 13, 16, 84),
        (0, 8, 32, 52, 85),
        (0, 11, 17, 42, 79),
    ]
    blocks = [tuple((x + t) % 90 for x in row) for row in full for t in range(0, 90, 2)]
    blocks.extend(tuple(range(j, 90, 18)) for j in range(18))
    return blocks


def fill4() -> list[tuple[int, ...]]:
    """5-GDD of type 4^15 (168 blocks) from the (61,5,1) difference family mod 61 minus point 0.
    The 15 blocks through point 0 define the 15 groups of size 4; relabel group j (0..14)
    as {15*r + j : r in 0..3}."""
    base = [(0, 1, 15, 43, 50), (0, 2, 40, 10, 34), (0, 3, 16, 25, 20)]
    bibd = [tuple(sorted((x + t) % 61 for x in b)) for b in base for t in range(61)]
    groups0 = sorted(tuple(x for x in b if x != 0) for b in bibd if 0 in b)
    assert len(groups0) == 15 and all(len(g) == 4 for g in groups0)
    relabel: dict[int, int] = {}
    for team, grp in enumerate(groups0):
        for row, pt in enumerate(grp):
            relabel[pt] = 15 * row + team
    assert len(relabel) == 60
    return [tuple(relabel[x] for x in b) for b in bibd if 0 not in b]


def verify_local(n: int, blocks: list[tuple[int, ...]], ok_fn, sizes=(5,)) -> None:
    counts = array("I", [0]) * (n * n)
    seen = set()
    for b in blocks:
        assert len(b) in sizes
        canon = tuple(sorted(b))
        assert len(set(canon)) == len(canon) and all(0 <= x < n for x in canon)
        assert canon not in seen
        seen.add(canon)
        for i in range(len(canon)):
            a = canon[i]
            for j in range(i + 1, len(canon)):
                c = canon[j]
                counts[a * n + c] += 1
                counts[c * n + a] += 1
    for a in range(n):
        for b in range(a + 1, n):
            exp = 1 if ok_fn(a, b) else 0
            assert counts[a * n + b] == exp, (n, a, b, counts[a * n + b], exp)


def assemble():
    groups, lines = build_master()
    patterns = {4: fill4(), 5: grid5(), 6: fill6(), 7: grid7()}
    for k, pattern in patterns.items():
        verify_local(15*k, pattern, lambda x, y: x%15 != y%15 and
                     (k in (4, 6) or x//15 != y//15))
    blocks = [tuple(sorted(15*rows[x//15]+x%15 for x in b))
              for rows in groups+lines for b in patterns[len(rows)]]
    assert len(blocks) == 57498
    assert Counter(x for b in blocks for x in b) == dict.fromkeys(range(1110), 259)
    verify_local(1110, blocks, lambda x,y: x%15 != y%15)
    print("75-point PBD, master, local designs and all 615495 pairs passed")
    return sorted(blocks)


if __name__ == "__main__":
    blocks = assemble()
    data = "".join(" ".join(map(str, b)) + "\n" for b in blocks).encode("ascii")
    digest = sha256(data).hexdigest()
    out = Path(__file__).with_name("blocks_74_15.txt")
    out.write_bytes(data)
    print(f"Wrote {out} ({len(data)} bytes), SHA-256 = {digest}")
