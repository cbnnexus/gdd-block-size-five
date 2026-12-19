#!/usr/bin/env python3
"""Deterministic, self-contained builder for a 5-GDD of type 22^15.

Construction: two-layer action of the nonabelian group
G_165 = (Z_11 rtimes C_5) x Z_3 on 330 points (15 groups of size 22,
with group = x mod 15): 4 conjugate Sylow-5 short orbits in layer 1
(33 blocks each = 132 blocks) and 30 full orbits (165 blocks each =
4,950 blocks), totaling 5,082 blocks.

Output format: 5,082 sorted 5-tuples of integers in 0..329, LF-only,
with groups defined by x mod 15.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

# Action of C_5 on Z_11: multiplication by 4 mod 11 (order 5).
POW4 = (1, 4, 5, 9, 3)

# Point encoding in 0..329:
#   layer l in {0, 1}, group element g = 15*x + 3*c + z in 0..164
#   (x in Z_11, c in C_5, z in Z_3), point p = 165*l + g.
#   Because 165 = 11*15, p mod 15 = g mod 15 = 3*c + z in 0..14.

# Four short-orbit parameters u in Z_11, all in layer l = 1 (s = 11*l + u = 18, 19, 20, 17).
SHORT_ORBITS = (
    (1, 7),
    (1, 8),
    (1, 9),
    (1, 6),
)

# Thirty full starter blocks in 0..329 (23 of type (2,3), 4 of type (4,1), 3 of type (5,0)).
FULL_STARTERS = (
    (165, 328, 287, 119, 39),
    (165, 322, 269, 114, 4),
    (165, 312, 275, 78, 41),
    (165, 168, 227, 19, 58),
    (165, 293, 249, 146, 149),
    (165, 241, 329, 18, 159),
    (165, 246, 308, 131, 133),
    (165, 166, 290, 55, 81),
    (165, 247, 245, 68, 9),
    (165, 204, 203, 157, 1),
    (165, 327, 284, 158, 115),
    (165, 295, 306, 91, 42),
    (165, 191, 219, 47, 126),
    (165, 223, 258, 161, 139),
    (165, 294, 256, 108, 35),
    (165, 232, 226, 2, 44),
    (165, 267, 302, 144, 121),
    (165, 184, 236, 93, 87),
    (165, 197, 297, 61, 69),
    (165, 213, 221, 53, 70),
    (165, 260, 190, 6, 17),
    (165, 248, 310, 59, 28),
    (165, 176, 319, 98, 97),
    (165, 3, 122, 37, 72),
    (165, 88, 25, 142, 84),
    (165, 48, 101, 74, 16),
    (165, 107, 129, 116, 65),
    (0, 8, 39, 131, 162),
    (0, 16, 36, 116, 127),
    (0, 19, 68, 110, 153),
)


def gid(x: int, c: int, z: int) -> int:
    return 15 * x + 3 * c + z


def g_mul(a: int, b: int) -> int:
    x1, r1 = divmod(a, 15)
    c1, z1 = divmod(r1, 3)
    x2, r2 = divmod(b, 15)
    c2, z2 = divmod(r2, 3)
    return gid((x1 + POW4[c1] * x2) % 11, (c1 + c2) % 5, (z1 + z2) % 3)


def act(a: int, pt: int) -> int:
    l, g = divmod(pt, 165)
    return 165 * l + g_mul(a, g)


def build_blocks() -> list[tuple[int, int, int, int, int]]:
    # Verify POW4 matches 4^c mod 11
    w = 1
    for c in range(5):
        assert POW4[c] == w
        w = (w * 4) % 11
    assert w == 1

    blocks: set[tuple[int, int, int, int, int]] = set()

    # 1. Four short orbits (33 blocks each = 132 blocks)
    for l, u in SHORT_ORBITS:
        starter = [165 * l + gid((POW4[c] * u) % 11, c, 0) for c in range(5)]
        orb = {tuple(sorted(act(a, p) for p in starter)) for a in range(165)}
        assert len(orb) == 33, f"expected short orbit size 33 for (l={l}, u={u}), got {len(orb)}"
        blocks.update(orb)

    # 2. Thirty full orbits (165 blocks each = 4,950 blocks)
    for starter in FULL_STARTERS:
        orb = {tuple(sorted(act(a, p) for p in starter)) for a in range(165)}
        assert len(orb) == 165, f"expected full orbit size 165 for {starter}, got {len(orb)}"
        blocks.update(orb)

    res = sorted(blocks)
    assert len(res) == 5082, f"expected 5082 blocks, got {len(res)}"
    return res


def main(argv: list[str]) -> int:
    out_path = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent / "blocks_22_15.txt"
    blocks = build_blocks()
    payload = ("\n".join(" ".join(str(x) for x in b) for b in blocks) + "\n").encode("ascii")
    out_path.write_bytes(payload)
    sha = hashlib.sha256(payload).hexdigest()
    print(f"Wrote {len(blocks)} blocks ({len(payload)} bytes, sha256={sha}) to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
