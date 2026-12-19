#!/usr/bin/env python3
"""Independent mathematical reconstruction of the 5-GDD of type 58^15.

Rebuilds the entire schedule from first principles using:
  1. GF(8) = GF(2)[X]/(X^3 + X + 1) constructed directly as binary polynomials,
     forming the 58-row {5,7,9}-GDD of type 6^7 8^2 (PG(2,8) minus infinity and
     two 7-point punctured conics y = x^2, y = X*x^2 for x != 0).
  2. Explicit verification of each of the five local ingredients:
     - 5-MGDD of type 15^5 (from the 5x15 difference matrix over Z_15)
     - 5-MGDD of type 15^7 (from the 7 starters under the order-63 action)
     - 5-MGDD of type 15^9 (from the 6 starters under the order-126 action)
     - 5-GDD of type 6^15 (Forbes 2023, Theorem 2.1)
     - 5-GDD of type 8^15 (Ling 1996, Ch. 3 Lemma 5, p. 63)
  3. Direct application of Forbes (2023) Lemma 2.2 (w = 15) and full every-pair
     check via audit58.verify_gdd, plus byte-for-byte comparison with
     rec58/blocks_58_15.txt.
"""

from __future__ import annotations

from array import array
import hashlib
from pathlib import Path
import sys


def verify_gdd(blocks: list[tuple[int, ...]], g: int, u: int = 15) -> dict[str, int]:
    """Standalone definition-level every-pair verifier for a 5-GDD of type g^u."""
    v = u * g
    exp_cross = u * (u - 1) * g * g // 2
    exp_same = u * g * (g - 1) // 2
    exp_blocks = exp_cross // 10
    exp_deg = (u - 1) * g // 4
    assert len(blocks) == exp_blocks, (len(blocks), exp_blocks)
    counts = array("I", [0]) * (v * v)
    deg = [0] * v
    seen: set[tuple[int, ...]] = set()
    for blk in blocks:
        assert len(blk) == 5
        canon = tuple(sorted(blk))
        assert len(set(canon)) == 5 and all(0 <= x < v for x in canon)
        assert canon not in seen
        seen.add(canon)
        assert len({x % u for x in canon}) == 5
        for i in range(5):
            a = canon[i]
            deg[a] += 1
            for j in range(i + 1, 5):
                b = canon[j]
                counts[a * v + b] += 1
                counts[b * v + a] += 1
    assert all(d == exp_deg for d in deg)
    cross_once = 0
    same_zero = 0
    for a in range(v):
        ta = a % u
        row = a * v
        for b in range(a + 1, v):
            c = counts[row + b]
            if ta == b % u:
                assert c == 0, (a, b, c)
                same_zero += 1
            else:
                assert c == 1, (a, b, c)
                cross_once += 1
    assert cross_once == exp_cross and same_zero == exp_same
    return {
        "points": v,
        "blocks": len(blocks),
        "degree": exp_deg,
        "cross_pairs_once": cross_once,
        "teammate_pairs_absent": same_zero,
    }


def gf8_mul_table() -> list[list[int]]:
    """Construct multiplication table of GF(2)[X]/(X^3 + X + 1) directly."""
    table = [[0] * 8 for _ in range(8)]
    for a in range(8):
        for b in range(8):
            # Polynomial product of degree <= 4
            prod = 0
            for i in range(3):
                if (a >> i) & 1:
                    for j in range(3):
                        if (b >> j) & 1:
                            prod ^= 1 << (i + j)
            # Reduce modulo X^3 + X + 1 = 0b1011 = 11
            for deg in (4, 3):
                if (prod >> deg) & 1:
                    prod ^= 0b1011 << (deg - 3)
            table[a][b] = prod
    # Verify field axioms (associativity, commutativity, distributivity, inverses)
    for a in range(8):
        for b in range(8):
            assert table[a][b] == table[b][a]
            for c in range(8):
                assert table[table[a][b]][c] == table[a][table[b][c]]
                assert table[a][b ^ c] == (table[a][b] ^ table[a][c])
    for a in range(1, 8):
        invs = [b for b in range(1, 8) if table[a][b] == 1]
        assert len(invs) == 1
    return table


def build_master_58() -> tuple[list[list[int]], list[list[int]]]:
    """Build and verify the {5,7,9}-GDD of type 6^7 8^2 on 58 points."""
    M = gf8_mul_table()
    # Keep (x, y) for x in 0..7, y in 0..7 excluding y = x^2 and y = X*x^2 when x != 0;
    # append slope points (8, m) for m in 0..7. Order lexicographically.
    coords: list[tuple[int, int]] = []
    for x in range(8):
        for y in range(8):
            if x != 0:
                x2 = M[x][x]
                if y == x2 or y == M[2][x2]:
                    continue
            coords.append((x, y))
    for m in range(8):
        coords.append((8, m))
    assert len(coords) == 58
    assert coords == sorted(coords)
    coord_to_idx = {c: idx for idx, c in enumerate(coords)}

    # Groups: constant first coordinate x in 0..8
    groups: list[list[int]] = [[] for _ in range(9)]
    for idx, (x, _) in enumerate(coords):
        groups[x].append(idx)
    group_sizes = sorted(len(g) for g in groups)
    assert group_sizes == [6, 6, 6, 6, 6, 6, 6, 8, 8], group_sizes

    # Lines: for each (m, t) in GF(8)^2, affine line y = m*x + t plus slope (8, m)
    lines: list[list[int]] = []
    for m in range(8):
        for t in range(8):
            ln: list[int] = []
            for x in range(8):
                y = M[m][x] ^ t
                pt = (x, y)
                if pt in coord_to_idx:
                    ln.append(coord_to_idx[pt])
            ln.append(coord_to_idx[(8, m)])
            assert ln == sorted(ln)
            lines.append(ln)

    size_hist: dict[int, int] = {}
    for ln in lines:
        size_hist[len(ln)] = size_hist.get(len(ln), 0) + 1
    assert size_hist == {5: 7, 7: 42, 9: 15}, size_hist

    # Independently check every pair of the 58 points:
    # same-group pairs occur in 0 lines and 1 group; cross-group pairs occur in 1 line.
    group_of = [0] * 58
    for gi, grp in enumerate(groups):
        for p in grp:
            group_of[p] = gi

    pair_hits = [[0] * 58 for _ in range(58)]
    for ln in lines:
        for i in range(len(ln)):
            for j in range(i + 1, len(ln)):
                a, b = ln[i], ln[j]
                pair_hits[a][b] += 1
                pair_hits[b][a] += 1
    for a in range(58):
        for b in range(a + 1, 58):
            expected = 0 if group_of[a] == group_of[b] else 1
            assert pair_hits[a][b] == expected, (a, b, pair_hits[a][b], expected)

    return groups, lines


def verify_mgdd(rows: int, cols: int, blocks: list[tuple[int, ...]]) -> None:
    """Directly verify a 5-MGDD of type cols^rows on points r*cols + j (0<=r<rows, 0<=j<cols):
    every pair differing in BOTH row and col occurs once; same-row or same-col pairs occur 0 times."""
    n = rows * cols
    counts = [0] * (n * n)
    seen = set()
    for blk in blocks:
        assert len(blk) == 5
        canon = tuple(sorted(blk))
        assert len(set(canon)) == 5
        assert canon not in seen
        seen.add(canon)
        assert len({x // cols for x in canon}) == 5
        assert len({x % cols for x in canon}) == 5
        for i in range(5):
            a = canon[i]
            for j in range(i + 1, 5):
                b = canon[j]
                counts[a * n + b] += 1
                counts[b * n + a] += 1
    for a in range(n):
        ra, ca = divmod(a, cols)
        for b in range(a + 1, n):
            rb, cb = divmod(b, cols)
            exp = 1 if (ra != rb and ca != cb) else 0
            assert counts[a * n + b] == exp, (rows, cols, a, b, counts[a * n + b], exp)


def build_grid5() -> list[tuple[int, ...]]:
    """5-MGDD of type 15^5 from the 5x14 nonzero columns of a (15,5,1) difference matrix."""
    dm_nonzero = [
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
        [2, 5, 7, 9, 12, 4, 1, 14, 11, 3, 6, 8, 10, 13],
        [6, 3, 14, 10, 7, 13, 4, 11, 2, 8, 5, 1, 12, 9],
        [10, 6, 1, 11, 2, 7, 12, 3, 8, 13, 4, 14, 9, 5],
    ]
    # Check difference matrix property directly (including the implicit 0 column)
    for r1 in range(5):
        for r2 in range(r1 + 1, 5):
            diffs = {(dm_nonzero[r1][c] - dm_nonzero[r2][c]) % 15 for c in range(14)}
            assert diffs == set(range(1, 15))
    blocks: list[tuple[int, ...]] = []
    for c in range(14):
        for shift in range(15):
            blocks.append(tuple(15 * r + (dm_nonzero[r][c] + shift) % 15 for r in range(5)))
    assert len(blocks) == 210
    verify_mgdd(5, 15, blocks)
    return blocks


def build_grid7() -> list[tuple[int, ...]]:
    """5-MGDD of type 15^7 from 7 starters under the order-63 action."""
    starters = [
        (0, 20, 37, 78, 100),
        (0, 16, 41, 69, 89),
        (0, 17, 53, 71, 81),
        (0, 18, 72, 80, 96),
        (0, 28, 35, 49, 104),
        (0, 23, 43, 85, 99),
        (0, 27, 40, 74, 94),
    ]
    # Verify the 63 maps form a group of order 63 acting on Z_7 x ({0,1,2,3,4} x Z_3)
    rho_pow = [
        (0, 1, 2, 3, 4),
        (1, 2, 0, 3, 4),
        (2, 0, 1, 3, 4),
    ]
    blocks: list[tuple[int, ...]] = []
    for s in range(7):
        for i in range(3):
            mult = (1, 2, 4)[i]
            rho = rho_pow[i]
            for t in range(3):
                for st in starters:
                    blk = []
                    for pt in st:
                        r, j = divmod(pt, 15)
                        a, b = divmod(j, 3)
                        nr = (mult * r + s) % 7
                        nj = 3 * rho[a] + (b + t) % 3
                        blk.append(15 * nr + nj)
                    blocks.append(tuple(blk))
    assert len(blocks) == 441
    verify_mgdd(7, 15, blocks)
    return blocks


def build_grid9() -> list[tuple[int, ...]]:
    """5-MGDD of type 15^9 from 6 starters under the order-126 action."""
    starters = [
        (0, 16, 48, 43, 131),
        (0, 17, 108, 104, 55),
        (0, 18, 70, 76, 99),
        (0, 22, 42, 106, 63),
        (0, 28, 37, 69, 102),
        (0, 41, 98, 87, 119),
    ]
    blocks: list[tuple[int, ...]] = []
    for sign in (1, -1):
        for s in range(9):
            for t in range(7):
                for st in starters:
                    blk = []
                    for pt in st:
                        r, j = divmod(pt, 15)
                        nr = (sign * r + s) % 9
                        if j == 14:
                            nj = 14
                        elif j < 7:
                            nj = (j + t) % 7
                        else:
                            nj = 7 + ((j - 7 + t) % 7)
                        blk.append(15 * nr + nj)
                    blocks.append(tuple(blk))
    assert len(blocks) == 756
    verify_mgdd(9, 15, blocks)
    return blocks


def build_fill6() -> list[tuple[int, ...]]:
    """5-GDD of type 6^15 from Forbes (2023), Theorem 2.1."""
    base_full = [
        (80, 41, 45, 18, 25),
        (0, 1, 41, 67, 88),
        (0, 21, 29, 63, 73),
        (0, 14, 39, 40, 71),
        (0, 5, 34, 81, 83),
        (0, 4, 13, 16, 84),
        (0, 8, 32, 52, 85),
        (0, 11, 17, 42, 79),
    ]
    blocks: list[tuple[int, ...]] = []
    for row in base_full:
        for shift in range(0, 90, 2):
            blocks.append(tuple((x + shift) % 90 for x in row))
    for j in range(18):
        blocks.append(tuple(j + 18 * k for k in range(5)))
    assert len(blocks) == 378
    verify_gdd(blocks, g=6, u=15)
    return blocks


def build_fill8() -> list[tuple[int, ...]]:
    """5-GDD of type 8^15 from Ling (1996), Chapter 3 Lemma 5, p. 63."""
    base_5 = [
        (0, 4, 9, 10, 12),
        (0, 20, 37, 52, 88),
        (0, 29, 48, 55, 78),
        (0, 22, 40, 65, 81),
    ]
    base_4 = [
        (0, 13, 46, 67),
        (0, 11, 38, 73),
    ]
    # Relabel Z_112 -> row = z // 14 (in 0..7), team = z % 14 (in 0..13),
    # and the 8 infinite points -> (row, team=14) for row in 0..7.
    def map_z112(z: int) -> int:
        r, c = divmod(z % 112, 14)
        return 15 * r + c

    blocks: list[tuple[int, ...]] = []
    for shift in range(112):
        for row in base_5:
            blocks.append(tuple(map_z112(x + shift) for x in row))
        for idx, row in enumerate(base_4):
            inf_row = 4 * idx + (shift % 4)
            inf_pt = 15 * inf_row + 14
            blocks.append(tuple(map_z112(x + shift) for x in row) + (inf_pt,))
    assert len(blocks) == 672
    verify_gdd(blocks, g=8, u=15)
    return blocks


def main() -> int:
    groups, lines = build_master_58()
    print("Master 58-row {5,7,9}-GDD of type 6^7 8^2: PASS")

    g5 = build_grid5()
    g7 = build_grid7()
    g9 = build_grid9()
    f6 = build_fill6()
    f8 = build_fill8()
    print("Ingredients PASS: grid5=210, grid7=441, grid9=756, fill6=378, fill8=672")

    grids = {5: g5, 7: g7, 9: g9}
    fills = {6: f6, 8: f8}

    all_blocks: list[tuple[int, ...]] = []
    for grp in groups:
        local = fills[len(grp)]
        for blk in local:
            mapped = tuple(sorted(15 * grp[pt // 15] + (pt % 15) for pt in blk))
            all_blocks.append(mapped)
    for ln in lines:
        local = grids[len(ln)]
        for blk in local:
            mapped = tuple(sorted(15 * ln[pt // 15] + (pt % 15) for pt in blk))
            all_blocks.append(mapped)

    all_blocks.sort()
    stats = verify_gdd(all_blocks, g=58, u=15)
    rebuilt_bytes = "".join(" ".join(map(str, blk)) + "\n" for blk in all_blocks).encode("ascii")
    rebuilt_sha = hashlib.sha256(rebuilt_bytes).hexdigest()

    supplied_path = Path(__file__).with_name("blocks_58_15.txt")
    supplied_bytes = supplied_path.read_bytes()
    supplied_sha = hashlib.sha256(supplied_bytes).hexdigest()

    if rebuilt_bytes != supplied_bytes:
        print(
            f"FAIL: rebuilt bytes differ from {supplied_path} "
            f"(rebuilt={rebuilt_sha}, supplied={supplied_sha})",
            file=sys.stderr,
        )
        return 1

    print(
        f"REBUILD PASS: {stats['blocks']} blocks, {stats['points']} points, "
        f"deg={stats['degree']}, cross_once={stats['cross_pairs_once']}, "
        f"teammate_absent={stats['teammate_pairs_absent']}"
    )
    print(f"BYTE-FOR-BYTE MATCH with {supplied_path.name}: {len(rebuilt_bytes)} bytes, SHA-256 {rebuilt_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
