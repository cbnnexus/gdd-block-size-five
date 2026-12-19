#!/usr/bin/env python3
"""Deterministic builder and exhaustive verifier for an index-one 5-GDD of type 82^15.

Python 3.10+, standard library only.
Applies Forbes (2023), Lemma 2.2 (w = 15) to a {5,7}-GDD of type 6^11 16^1 on 82 points:
  - 11 groups of size 6 filled by Forbes (2023) Theorem 2.1 (6^15, 378 blocks each)
  - 1 group of size 16 filled by 4^15 (from the (61,5,1) difference family mod 61 minus 0,
    168 blocks) inflated by TD(5,4) over GF(4) via Forbes Lemma 2.1 (16^15, 2,688 blocks)
  - 165 blocks of size 5 inflated by a 5-MGDD of type 15^5 (210 blocks each)
  - 66 blocks of size 7 inflated by a 5-MGDD of type 15^7 (441 blocks each)
Total: 11*378 + 2688 + 165*210 + 66*441 = 70,602 blocks on 1,230 points (teams x mod 15).
"""

from __future__ import annotations

from array import array
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path


def build_master_82() -> tuple[list[list[int]], list[list[int]]]:
    """Build the {5,7}-GDD of type 6^11 16^1 on 82 points:
      - Points 0..65: (x, l) encoded as 11*l + x for x in Z_11, l in 0..5.
        Groups 0..10 (size 6 each): {11*l + x : l in 0..5} for x in 0..10.
      - Points 66..81: group 11 (size 16), split into:
          * f_0..f_4 = points 66..70 (fixed under Z_11 shift)
          * c_0..c_10 = points 71..81 (cycled by +1 mod 11 under Z_11 shift)
    """
    q = 11
    rho = (0, 2, 3, 4, 5, 1)

    def shift_ord(p: int, s: int) -> int:
        l, x = divmod(p, q)
        return l * q + (x + s) % q

    def M_ord(p: int) -> int:
        l, x = divmod(p, q)
        return rho[l] * q + (3 * x) % q

    groups: list[list[int]] = [[11 * l + x for l in range(6)] for x in range(11)]
    groups.append(list(range(66, 82)))
    assert len(groups) == 12 and [len(g) for g in groups] == [6] * 11 + [16]

    # Seed blocks on 0..65:
    # B5 is M-invariant; A0, A1, A2 generate 15 four-blocks under M (together with B5 they
    # partition all 66 points of 0..65, giving the 1 seven-block + 15 five-blocks on c_0).
    # B0..B4 give the 5 base seven-blocks on f_0..f_4.
    B5 = (0, 12, 25, 42, 49, 59)
    A_seeds = [
        (1, 7, 22, 31),
        (13, 23, 29, 20),
        (16, 41, 39, 21),
    ]
    B_fixed = [
        (0, 13, 28, 40, 54, 63),
        (0, 14, 31, 38, 48, 56),
        (0, 15, 23, 36, 53, 60),
        (0, 17, 29, 43, 52, 57),
        (0, 20, 27, 37, 45, 58),
    ]

    # Expand A_seeds under M (order 5) -> 15 four-blocks
    A_all: list[tuple[int, ...]] = []
    for seed in A_seeds:
        cur = seed
        for _ in range(5):
            A_all.append(cur)
            cur = tuple(M_ord(p) for p in cur)
    assert len(A_all) == 15

    # Verify B5 + A_all partition all 66 ordinary points 0..65
    part_pts = list(B5) + [p for blk in A_all for p in blk]
    assert len(part_pts) == 66 and set(part_pts) == set(range(66))

    lines: list[list[int]] = []
    # 5 fixed points f_0..f_4 (points 66..70), each with 11 shifts of its 6-block -> 55 blocks of size 7
    for k, blk in enumerate(B_fixed):
        fk = 66 + k
        for s in range(q):
            lines.append(sorted([shift_ord(p, s) for p in blk] + [fk]))
    # 11 cycled points c_0..c_10 (points 71..81):
    # 11 shifts of B5 + c_s -> 11 blocks of size 7
    for s in range(q):
        cs = 71 + s
        lines.append(sorted([shift_ord(p, s) for p in B5] + [cs]))
        # 15 four-blocks shifted by s + c_s -> 165 blocks of size 5
        for blk in A_all:
            lines.append(sorted([shift_ord(p, s) for p in blk] + [cs]))

    assert len(lines) == 66 + 165
    assert Counter(len(ln) for ln in lines) == {5: 165, 7: 66}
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


def fill16() -> list[tuple[int, ...]]:
    """5-GDD of type 16^15 (2,688 blocks) by inflating 4^15 by TD(5,4) over GF(4).
    GF(4) = GF(2)[X]/(X^2 + X + 1): elements 0, 1, 2=X, 3=X+1."""
    gf4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    # The five columns represent distinct projective directions over GF(4).
    td54: list[tuple[int, int, int, int, int]] = []
    for a in range(4):
        for b in range(4):
            td54.append((a, b, a ^ b, a ^ gf4_mul[2][b], a ^ gf4_mul[3][b]))
    assert len(td54) == 16

    base4 = fill4()
    assert len(base4) == 168
    blocks: list[tuple[int, ...]] = []
    for blk in base4:
        # Each point x = 15*r + team in 0..59 inflates to 4 rows: 4*r + c (c in 0..3) in the same team!
        for t in td54:
            blocks.append(tuple(15 * (4 * (x // 15) + c) + (x % 15) for x, c in zip(blk, t)))
    assert len(blocks) == 2688
    return blocks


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


def assemble() -> list[tuple[int, ...]]:
    groups, lines = build_master_82()
    # Verify master 82-row {5,7}-GDD of type 6^11 16^1
    grp_of = [0] * 82
    for gi, grp in enumerate(groups):
        for p in grp:
            grp_of[p] = gi
    verify_local(82, [tuple(ln) for ln in lines], lambda a, b: grp_of[a] != grp_of[b], sizes=(5, 7))
    print("Master 82-row {5,7}-GDD(6^11 16^1): PASS (165 five-blocks, 66 seven-blocks)")

    g5 = grid5()
    g7 = grid7()
    f6 = fill6()
    f16 = fill16()
    verify_local(75, g5, lambda a, b: a % 15 != b % 15 and a // 15 != b // 15)
    verify_local(105, g7, lambda a, b: a % 15 != b % 15 and a // 15 != b // 15)
    verify_local(90, f6, lambda a, b: a % 15 != b % 15)
    verify_local(240, f16, lambda a, b: a % 15 != b % 15)
    print("Local ingredients PASS: grid5=210, grid7=441, fill6=378, fill16=2688")

    grids = {5: g5, 7: g7}
    fills = {6: f6, 16: f16}

    blocks: list[tuple[int, ...]] = []
    for grp in groups:
        for row in fills[len(grp)]:
            blocks.append(tuple(sorted(15 * grp[x // 15] + x % 15 for x in row)))
    for ln in lines:
        for row in grids[len(ln)]:
            blocks.append(tuple(sorted(15 * ln[x // 15] + x % 15 for x in row)))
    blocks.sort()

    # Full every-pair verification on all 1,230 points (755,835 pairs)!
    assert len(blocks) == 70602
    verify_local(1230, blocks, lambda a, b: a % 15 != b % 15)
    deg = Counter(x for b in blocks for x in b)
    assert deg == dict.fromkeys(range(1230), 287)
    print("FULL 82^15 VERIFICATION PASS: 1230 points, 70602 blocks, deg=287, 706020 cross once, 49815 teammate absent!")
    return blocks


if __name__ == "__main__":
    blocks = assemble()
    data = "".join(" ".join(map(str, b)) + "\n" for b in blocks).encode("ascii")
    digest = sha256(data).hexdigest()
    out = Path(__file__).with_name("blocks_82_15.txt")
    out.write_bytes(data)
    print(f"Wrote {out} ({len(data)} bytes), SHA-256 = {digest}")
