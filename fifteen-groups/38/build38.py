#!/usr/bin/env python3
"""Deterministic, self-contained builder for a 5-GDD of type 38^15.

Construction: 38^15 = 32^15 + 6^15 using the nonabelian group
G_480 = Z_3 x Z_2 x (F_16 rtimes C_5) acting on 480 ordinary points
(15 groups of size 32) and 90 extra points (15 groups of size 6), with
the 90 extra points filled by Forbes (2023) Theorem 2.1's 5-GDD(6^15).

Output format: 15,162 sorted 5-tuples of integers in 0..569, LF-only,
with groups defined by x mod 15.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

# GF(16) = F_2[X] / (X^4 + X + 1), primitive element omega = X (int 2),
# C_5 generator omega^3 = X^3 (int 8) of multiplicative order 5.
W3_POWERS = (1, 8, 12, 10, 15)  # omega^(3c) for c = 0, 1, 2, 3, 4

# Four conjugate Sylow-5 short-orbit parameters u in F_16 (96 blocks each = 384 blocks)
SHORT_U = (13, 4, 9, 10)

# Nine full ordinary starter blocks in G_480 (480 blocks each = 4,320 blocks).
# Encoding of g = (z, c, p, v) in Z_3 x C_5 x Z_2 x F_16:
#   team t = 5*z + c in 0..14,  g = (t << 5) | (p << 4) | v in 0..479.
ORDINARY_STARTERS = (
    (0, 38, 85, 292, 449),
    (0, 32, 76, 213, 432),
    (0, 33, 70, 103, 349),
    (0, 36, 111, 238, 477),
    (0, 41, 308, 372, 436),
    (0, 73, 178, 271, 367),
    (0, 35, 198, 357, 450),
    (0, 39, 327, 363, 420),
    (0, 46, 262, 388, 461),
)

# Twenty-one mixed starter blocks (h, x0, x1, x2, x3) (480 blocks each = 10,080 blocks),
# pairing extra point (team=0, h, p=0) with four ordinary points x0..x3 in G_480.
MIXED_STARTERS = (
    (0, 99, 293, 186, 346),
    (0, 174, 331, 84, 284),
    (0, 78, 352, 120, 471),
    (0, 47, 421, 240, 377),
    (0, 202, 391, 308, 446),
    (0, 129, 236, 49, 218),
    (0, 261, 455, 152, 403),
    (1, 77, 300, 61, 215),
    (1, 224, 321, 186, 438),
    (1, 111, 429, 310, 476),
    (1, 270, 353, 120, 404),
    (1, 134, 384, 273, 348),
    (1, 34, 205, 83, 380),
    (1, 167, 457, 149, 246),
    (2, 132, 326, 61, 310),
    (2, 40, 448, 87, 434),
    (2, 229, 359, 273, 410),
    (2, 171, 399, 214, 372),
    (2, 260, 417, 113, 189),
    (2, 64, 290, 250, 339),
    (2, 97, 207, 158, 465),
)

# 5-GDD of type 6^15 (Forbes 2023, Theorem 2.1, arXiv:2202.13911v2):
# 8 base blocks developed by +2 mod 90 (360 blocks) + 18 short blocks (18*i + j).
FORBES_SIX_STARTERS = (
    (80, 41, 45, 18, 25),
    (0, 1, 41, 67, 88),
    (0, 21, 29, 63, 73),
    (0, 14, 39, 40, 71),
    (0, 5, 34, 81, 83),
    (0, 4, 13, 16, 84),
    (0, 8, 32, 52, 85),
    (0, 11, 17, 42, 79),
)


def gf16_mul(a: int, b: int) -> int:
    res = 0
    for i in range(4):
        if (b >> i) & 1:
            res ^= a << i
    for bit in range(6, 3, -1):
        if (res >> bit) & 1:
            res ^= 0b10011 << (bit - 4)
    return res


def g_encode(z: int, c: int, p: int, v: int) -> int:
    return ((5 * z + c) << 5) | (p << 4) | v


def g_mul(x: int, y: int) -> int:
    t1, p1, v1 = x >> 5, (x >> 4) & 1, x & 15
    t2, p2, v2 = y >> 5, (y >> 4) & 1, y & 15
    z1, c1 = divmod(t1, 5)
    z2, c2 = divmod(t2, 5)
    return g_encode((z1 + z2) % 3, (c1 + c2) % 5, p1 ^ p2, v1 ^ gf16_mul(W3_POWERS[c1], v2))


def ord_label(g: int) -> int:
    """Map ordinary point g in 0..479 to 0..479 with group = label % 15."""
    return 15 * (g & 31) + (g >> 5)


def ext_label(team: int, h: int, p: int) -> int:
    """Map extra point (team in 0..14, h in 0..2, p in 0..1) to 480..569 with group = label % 15."""
    return 480 + 15 * (2 * h + p) + team


def fill6() -> list[tuple[int, int, int, int, int]]:
    out: list[tuple[int, int, int, int, int]] = []
    for base in FORBES_SIX_STARTERS:
        for i in range(45):
            out.append(tuple(sorted((x + 2 * i) % 90 for x in base)))
    for j in range(18):
        out.append(tuple(sorted(18 * i + j for i in range(5))))
    return out


def build_blocks() -> list[tuple[int, int, int, int, int]]:
    # Verify W3_POWERS matches omega^(3c) in GF(16)
    w = 1
    for c in range(5):
        assert W3_POWERS[c] == w
        w = gf16_mul(w, 8)
    assert w == 1

    blocks: set[tuple[int, int, int, int, int]] = set()

    # 1. Four short ordinary orbits (96 blocks each = 384 blocks)
    for u in SHORT_U:
        starter = [g_encode(0, c, 0, gf16_mul(W3_POWERS[c], u)) for c in range(5)]
        orb = {tuple(sorted(ord_label(g_mul(a, x)) for x in starter)) for a in range(480)}
        assert len(orb) == 96, f"expected short orbit size 96 for u={u}, got {len(orb)}"
        blocks.update(orb)

    # 2. Nine full ordinary orbits (480 blocks each = 4,320 blocks)
    for starter in ORDINARY_STARTERS:
        orb = {tuple(sorted(ord_label(g_mul(a, x)) for x in starter)) for a in range(480)}
        assert len(orb) == 480
        blocks.update(orb)

    # 3. Twenty-one mixed orbits (480 blocks each = 10,080 blocks)
    for h, x0, x1, x2, x3 in MIXED_STARTERS:
        starter = (x0, x1, x2, x3)
        orb = set()
        for a in range(480):
            ep = ext_label(a >> 5, h, (a >> 4) & 1)
            pts = [ep] + [ord_label(g_mul(a, x)) for x in starter]
            orb.add(tuple(sorted(pts)))
        assert len(orb) == 480
        blocks.update(orb)

    # 4. Forbes 6^15 fill on the 90 extra points 480..569 (378 blocks)
    for blk in fill6():
        blocks.add(tuple(sorted(480 + x for x in blk)))

    res = sorted(blocks)
    assert len(res) == 15162, f"expected 15162 blocks, got {len(res)}"
    return res


def main(argv: list[str]) -> int:
    out_path = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent / "blocks_38_15.txt"
    blocks = build_blocks()
    payload = ("\n".join(" ".join(str(x) for x in b) for b in blocks) + "\n").encode("ascii")
    out_path.write_bytes(payload)
    sha = hashlib.sha256(payload).hexdigest()
    print(f"Wrote {len(blocks)} blocks ({len(payload)} bytes, sha256={sha}) to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
