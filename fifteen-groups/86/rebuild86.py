#!/usr/bin/env python3
"""Independent from-scratch regenerator for the index-one 5-GDD of type 86^15.

Reconstructs every ingredient from its mathematical definition in PROOF86.md
using explicit (row, bit, col) coordinates, verifies each ingredient directly
over all pairs without symmetry assumptions, lifts and assembles all 77,658
blocks, and verifies byte-for-byte identity with blocks_86_15.txt.
"""

from __future__ import annotations

import hashlib
import sys
from itertools import combinations
from pathlib import Path

# Constants transcribed from PROOF86.md (and Forbes 2023 Thm 2.1 for 6^15)
LONG_GRID_5 = [
    (0, 5, 7, 17, 28),
    (0, 7, 2, 24, 25),
    (0, 17, 19, 16, 23),
    (0, 24, 13, 25, 29),
    (0, 26, 25, 7, 21),
]
SHORT_SLOPES_5 = [6, 9, 12]

LONG_GRID_6 = [
    (10, 7, 11, 18, 0, None),
    (3, 1, 12, 21, None, 0),
    (2, 23, 13, 7, None, 0),
    (22, 11, 24, 4, None, 0),
    (10, 27, 19, 5, None, 0),
    (6, 29, 16, 17, None, 0),
    (25, 9, 8, 26, None, 0),
    (20, 28, 18, 14, None, 0),
]
SHORT_SLOPES_6 = [3, 6]

FORBES_6_15_FULL = [
    (80, 41, 45, 18, 25),
    (0, 1, 41, 67, 88),
    (0, 21, 29, 63, 73),
    (0, 14, 39, 40, 71),
    (0, 5, 34, 81, 83),
    (0, 4, 13, 16, 84),
    (0, 8, 32, 52, 85),
    (0, 11, 17, 42, 79),
]

DF_61 = [
    (0, 1, 15, 43, 50),
    (0, 2, 40, 10, 34),
    (0, 3, 16, 25, 20),
]


def check_pair_design(
    points: list,
    blocks: list[tuple],
    should_cover,
    allowed_sizes: set[int],
    label: str,
) -> None:
    """Directly verify a pairwise combinatorial structure over all unordered pairs."""
    idx_of = {pt: i for i, pt in enumerate(points)}
    n = len(points)
    assert len(idx_of) == n, f"{label}: duplicate points"

    seen_blocks = set()
    counts = [[0] * n for _ in range(n)]
    for b in blocks:
        assert len(b) in allowed_sizes, f"{label}: invalid block size {len(b)}"
        ids = tuple(sorted(idx_of[p] for p in b))
        assert len(set(ids)) == len(ids), f"{label}: repeated point in block {b}"
        assert ids not in seen_blocks, f"{label}: duplicate block {b}"
        seen_blocks.add(ids)
        for i, j in combinations(ids, 2):
            counts[i][j] += 1

    covered = 0
    absent = 0
    for i in range(n):
        for j in range(i + 1, n):
            want = 1 if should_cover(points[i], points[j]) else 0
            got = counts[i][j]
            assert got == want, f"{label}: pair ({points[i]}, {points[j]}) count={got}, want={want}"
            if want:
                covered += 1
            else:
                absent += 1
    print(f"  [OK] {label}: {n} pts, {len(blocks)} blocks, {covered} pairs once, {absent} pairs absent")


def gf2_poly_mul(a: int, b: int, mod_poly: int, deg: int) -> int:
    res = 0
    for shift in range(deg):
        if (b >> shift) & 1:
            res ^= a << shift
    for bit in range(2 * deg - 2, deg - 1, -1):
        if (res >> bit) & 1:
            res ^= mod_poly << (bit - deg)
    return res


def check_field(q: int, mul_fn, label: str) -> None:
    """Verify finite field axioms for GF(2^d) with XOR addition."""
    for a in range(q):
        assert mul_fn(a, 0) == 0 and mul_fn(0, a) == 0
        assert mul_fn(a, 1) == a and mul_fn(1, a) == a
        if a != 0:
            invs = [b for b in range(1, q) if mul_fn(a, b) == 1]
            assert len(invs) == 1, f"{label}: element {a} inverse count {len(invs)}"
        for b in range(q):
            assert mul_fn(a, b) == mul_fn(b, a)
            for c in range(q):
                assert mul_fn(mul_fn(a, b), c) == mul_fn(a, mul_fn(b, c))
                assert mul_fn(a, b ^ c) == (mul_fn(a, b) ^ mul_fn(a, c))
    print(f"  [OK] {label}: all field axioms verified")


def build_master_43() -> tuple[list[list[int]], list[tuple[int, ...]]]:
    """Build truncated TD(6,8) -> {5,6}-GDD of type 8^5 3^1 on 43 rows."""
    mul8 = lambda a, b: gf2_poly_mul(a, b, 0b1011, 3)  # X^3 + X + 1
    check_field(8, mul8, "GF(8) = GF(2)[X]/(X^3+X+1)")

    # First check full TD(6, 8) on 48 points (part, val)
    td_points = [(part, val) for part in range(6) for val in range(8)]
    td_blocks = []
    for a in range(8):
        for b in range(8):
            blk = tuple((i, a ^ mul8(i, b)) for i in range(5)) + ((5, b),)
            td_blocks.append(blk)
    check_pair_design(
        td_points,
        td_blocks,
        lambda p, q: p[0] != q[0],
        {6},
        "TD(6,8)",
    )

    # Truncate part 5 to {0, 1, 2} and label point (part, val) -> 8*part + val in 0..42
    parts = [[8 * i + v for v in range(8)] for i in range(5)] + [[40, 41, 42]]
    part_of = {r: pi for pi, grp in enumerate(parts) for r in grp}
    lines: list[tuple[int, ...]] = []
    for blk in td_blocks:
        kept = tuple(8 * i + v for (i, v) in blk if i < 5 or v < 3)
        lines.append(kept)

    size5 = sum(1 for ln in lines if len(ln) == 5)
    size6 = sum(1 for ln in lines if len(ln) == 6)
    assert size5 == 40 and size6 == 24
    check_pair_design(
        list(range(43)),
        lines,
        lambda r1, r2: part_of[r1] != part_of[r2],
        {5, 6},
        "Master {5,6}-GDD of type 8^5 3^1 (43 rows)",
    )
    return parts, lines


def build_holey_grid(k: int) -> list[tuple[tuple[int, int, int], ...]]:
    """Build 5-HGDD on k rows x 15 columns x 2 points per cell in (row, bit, col) coordinates."""
    if k == 5:
        long_starters = LONG_GRID_5
        short_slopes = SHORT_SLOPES_5
        m = 4
    elif k == 6:
        long_starters = LONG_GRID_6
        short_slopes = SHORT_SLOPES_6
        m = 1
    else:
        raise ValueError(k)

    assert (m * m) % 15 == 1

    def act(pt: tuple[int, int, int], r: int, a: int, b: int) -> tuple[int, int, int]:
        row, bit, col = pt
        new_row = 5 if row == 5 else (row + r) % 5
        new_bit = bit ^ b
        factor = m if b == 1 else 1
        new_col = (a + factor * col) % 15
        return (new_row, new_bit, new_col)

    blocks: list[tuple[tuple[int, int, int], ...]] = []

    # Short starters: row i -> bit 0, col (i * t) % 15 for i = 0..4; 30 maps (r=0)
    for t in short_slopes:
        base = tuple((i, 0, (i * t) % 15) for i in range(5))
        for a in range(15):
            for b in range(2):
                blocks.append(tuple(act(pt, 0, a, b) for pt in base))

    # Long starters: 150 maps (r in 0..4, a in 0..14, b in 0..1)
    for starter in long_starters:
        base = tuple((i, x // 15, x % 15) for i, x in enumerate(starter) if x is not None)
        assert len(base) == 5
        for r in range(5):
            for a in range(15):
                for b in range(2):
                    blocks.append(tuple(act(pt, r, a, b) for pt in base))

    points = [(row, bit, col) for row in range(k) for bit in range(2) for col in range(15)]
    check_pair_design(
        points,
        blocks,
        lambda p, q: p[0] != q[0] and p[2] != q[2],
        {5},
        f"5-HGDD grid ({k} rows x 15 cols x 2 pts/cell)",
    )
    return blocks


def build_fill_6() -> list[tuple[tuple[int, int, int], ...]]:
    """Build 5-GDD of type 6^15 (3 rows x 2 bits x 15 cols) from Forbes (2023) Theorem 2.1."""
    raw_blocks: list[tuple[int, ...]] = []
    for base in FORBES_6_15_FULL:
        for shift in range(0, 90, 2):
            raw_blocks.append(tuple((x + shift) % 90 for x in base))
    # Short orbits: {0,18,36,54,72} and {1,19,37,55,73} shifted by +2j (0 <= j < 9)
    for start in (0, 1):
        for j in range(9):
            raw_blocks.append(tuple((start + 2 * j + 18 * s) % 90 for s in range(5)))

    assert len(raw_blocks) == 378
    # Convert 0..89 -> (row, bit, col) where label = 30*row + 15*bit + col
    to_coord = lambda x: (x // 30, (x % 30) // 15, x % 15)
    coord_blocks = [tuple(to_coord(x) for x in b) for b in raw_blocks]
    points = [(row, bit, col) for row in range(3) for bit in range(2) for col in range(15)]
    check_pair_design(
        points,
        coord_blocks,
        lambda p, q: p[2] != q[2],
        {5},
        "Fill 5-GDD of type 6^15 (3 rows x 2 bits x 15 cols)",
    )
    return coord_blocks


def build_fill_16() -> list[tuple[tuple[int, int, int], ...]]:
    """Build 5-GDD of type 16^15 (8 rows x 2 bits x 15 cols) from (61,5,1)-DF inflated by TD(5,4)."""
    # 1. (61, 5, 1)-BIBD
    bibd_blocks = [
        tuple(sorted((x + t) % 61 for x in base))
        for base in DF_61
        for t in range(61)
    ]
    check_pair_design(
        list(range(61)),
        bibd_blocks,
        lambda a, b: True,
        {5},
        "(61, 5, 1)-BIBD",
    )

    # 2. Delete point 0 -> 5-GDD of type 4^15 on 60 points (slot s in 0..3, col c in 0..14)
    zero_groups = sorted(tuple(x for x in b if x != 0) for b in bibd_blocks if 0 in b)
    assert len(zero_groups) == 15 and all(len(g) == 4 for g in zero_groups)
    pt_to_sc = {}
    for col, grp in enumerate(zero_groups):
        for slot, pt in enumerate(grp):
            pt_to_sc[pt] = (slot, col)
    assert len(pt_to_sc) == 60

    blocks_4_15 = [
        tuple(pt_to_sc[x] for x in b)
        for b in bibd_blocks
        if 0 not in b
    ]
    pts_4_15 = [(s, c) for s in range(4) for c in range(15)]
    check_pair_design(
        pts_4_15,
        blocks_4_15,
        lambda p, q: p[1] != q[1],
        {5},
        "Base 5-GDD of type 4^15",
    )

    # 3. TD(5, 4) over GF(4) = GF(2)[X]/(X^2+X+1)
    mul4 = lambda a, b: gf2_poly_mul(a, b, 0b111, 2)
    check_field(4, mul4, "GF(4) = GF(2)[X]/(X^2+X+1)")
    td54_pts = [(pos, val) for pos in range(5) for val in range(4)]
    td54_tuples = []
    td54_blocks = []
    for u in range(4):
        for v in range(4):
            row = (u, v, u ^ v, u ^ mul4(2, v), u ^ mul4(3, v))
            td54_tuples.append(row)
            td54_blocks.append(tuple((pos, val) for pos, val in enumerate(row)))
    check_pair_design(
        td54_pts,
        td54_blocks,
        lambda p, q: p[0] != q[0],
        {5},
        "TD(5,4)",
    )

    # 4. Inflate each point (slot, col) to 4 levels (4*slot + copy) in 0..15,
    #    where level = 2*row + bit -> row = level // 2 in 0..7, bit = level % 2 in 0..1.
    blocks_16_15: list[tuple[tuple[int, int, int], ...]] = []
    for blk in blocks_4_15:
        for copy_vec in td54_tuples:
            lifted = []
            for (slot, col), copy_idx in zip(blk, copy_vec):
                level = 4 * slot + copy_idx
                lifted.append((level // 2, level % 2, col))
            blocks_16_15.append(tuple(lifted))

    pts_16_15 = [(row, bit, col) for row in range(8) for bit in range(2) for col in range(15)]
    check_pair_design(
        pts_16_15,
        blocks_16_15,
        lambda p, q: p[2] != q[2],
        {5},
        "Fill 5-GDD of type 16^15 (8 rows x 2 bits x 15 cols)",
    )
    return blocks_16_15


def main() -> int:
    print("Independent rebuild of 5-GDD(86^15) from PROOF86.md:")
    parts, lines = build_master_43()
    grid5 = build_holey_grid(5)
    grid6 = build_holey_grid(6)
    fill6 = build_fill_6()
    fill16 = build_fill_16()

    grids = {5: grid5, 6: grid6}
    fills = {3: fill6, 8: fill16}

    def encode(global_row: int, bit: int, col: int) -> int:
        return 30 * global_row + 15 * bit + col

    all_blocks: list[tuple[int, int, int, int, int]] = []
    for ln in lines:
        for blk in grids[len(ln)]:
            pts = tuple(sorted(encode(ln[row], bit, col) for (row, bit, col) in blk))
            all_blocks.append(pts)  # type: ignore[arg-type]

    for grp in parts:
        for blk in fills[len(grp)]:
            pts = tuple(sorted(encode(grp[row], bit, col) for (row, bit, col) in blk))
            all_blocks.append(pts)  # type: ignore[arg-type]

    all_blocks.sort()
    assert len(all_blocks) == 77658, f"got {len(all_blocks)} blocks"

    rebuilt_bytes = "".join(f"{a} {b} {c} {d} {e}\n" for a, b, c, d, e in all_blocks).encode("ascii")
    rebuilt_sha = hashlib.sha256(rebuilt_bytes).hexdigest()
    print(f"  [OK] Assembled {len(all_blocks)} blocks ({len(rebuilt_bytes)} bytes), SHA-256 = {rebuilt_sha}")

    # Direct full-table verification of all 831,405 unordered pairs (self-contained under python -I)
    v = 1290
    total_pairs = v * (v - 1) // 2
    pair_counts = bytearray(total_pairs)
    row_offset = [x * (2 * v - x - 1) // 2 - x - 1 for x in range(v)]
    deg = [0] * v
    seen_b = set()
    for blk in all_blocks:
        assert len(blk) == 5 and blk[0] < blk[1] < blk[2] < blk[3] < blk[4] < v and blk[0] >= 0
        assert len({x % 15 for x in blk}) == 5
        assert blk not in seen_b
        seen_b.add(blk)
        for p in blk:
            deg[p] += 1
        for i in range(5):
            base = row_offset[blk[i]]
            for j in range(i + 1, 5):
                pair_counts[base + blk[j]] += 1
    assert all(d == 301 for d in deg)
    cross_once = same_zero = 0
    pos = 0
    for x in range(v):
        gx = x % 15
        for y in range(x + 1, v):
            c = pair_counts[pos]
            pos += 1
            if gx == y % 15:
                assert c == 0, f"teammate pair ({x},{y}) count={c}"
                same_zero += 1
            else:
                assert c == 1, f"cross pair ({x},{y}) count={c}"
                cross_once += 1
    assert cross_once == 776580 and same_zero == 54825 and pos == total_pairs
    print(f"  [OK] Direct full-table check: 77658 blocks, degree 301, {cross_once} cross once, {same_zero} same absent")

    target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("blocks_86_15.txt")
    if target.exists():
        disk_bytes = target.read_bytes()
        disk_sha = hashlib.sha256(disk_bytes).hexdigest()
        assert rebuilt_bytes == disk_bytes, f"BYTE MISMATCH: rebuilt={rebuilt_sha}, disk={disk_sha}"
        print(f"  [OK] EXACT BYTE-FOR-BYTE MATCH with {target.name} ({len(disk_bytes)} bytes, SHA-256 {disk_sha})")
    else:
        print(f"  [INFO] {target} not present; skipped disk comparison")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
