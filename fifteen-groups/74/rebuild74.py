#!/usr/bin/env python3
"""Independent rebuild of the 5-GDD of type 74^15 from the written recipe (PROOF74.md).

Checker's own program: the numerical constants (ten starters, difference matrix, seven grid
starters, three difference-family blocks, eight Forbes starters) are data copied from the
finder; every line of logic and every test here is written afresh, in (row, column)
coordinates, and each ingredient is tested against its definition by counting pairs in a
dictionary before it is used.

Usage: python -I rebuild74.py [FILE_TO_COMPARE]
Prints the SHA-256 of the rebuilt list and, when a file is given, whether it is identical
byte for byte.
"""
import hashlib
import sys
from itertools import combinations

W = 15                      # columns = teams

# ---------------------------------------------------------------- data (from the finder)
SEEDS75 = [
    [0, 25, 50, 51, 53, 57, 67],
    [7, 20, 26, 50, 55],
    [17, 27, 32, 50, 62],
    [1, 21, 30, 42, 50],
    [6, 9, 13, 23, 50],
    [4, 10, 36, 37, 50],
    [3, 19, 39, 41, 50],
    [31, 34, 38, 48, 50],
    [11, 12, 29, 35, 50],
    [14, 16, 28, 44, 50],
]
DM = [                      # rows of a (15,5,1) difference matrix over Z_15, zero column left out
    [0] * 14,
    list(range(1, 15)),
    [2, 5, 7, 9, 12, 4, 1, 14, 11, 3, 6, 8, 10, 13],
    [6, 3, 14, 10, 7, 13, 4, 11, 2, 8, 5, 1, 12, 9],
    [10, 6, 1, 11, 2, 7, 12, 3, 8, 13, 4, 14, 9, 5],
]
GRID7_STARTERS = [          # local labels 15*row + column
    (0, 20, 37, 78, 100), (0, 16, 41, 69, 89), (0, 17, 53, 71, 81), (0, 18, 72, 80, 96),
    (0, 28, 35, 49, 104), (0, 23, 43, 85, 99), (0, 27, 40, 74, 94),
]
DF61 = [(0, 1, 15, 43, 50), (0, 2, 40, 10, 34), (0, 3, 16, 25, 20)]
FORBES6 = [                 # Forbes (2023), Theorem 2.1: 6^15 on Z_90, groups = residues mod 15
    (80, 41, 45, 18, 25), (0, 1, 41, 67, 88), (0, 21, 29, 63, 73), (0, 14, 39, 40, 71),
    (0, 5, 34, 81, 83), (0, 4, 13, 16, 84), (0, 8, 32, 52, 85), (0, 11, 17, 42, 79),
]


def need(cond, msg):
    if not cond:
        raise SystemExit("REBUILD FAIL: " + msg)


def pair_counts(blocks):
    cnt = {}
    for b in blocks:
        need(len(set(b)) == len(b), "repeated point in a block")
        for p, q in combinations(sorted(b), 2):
            cnt[(p, q)] = cnt.get((p, q), 0) + 1
    return cnt


def exact(points, blocks, wanted, what):
    """Every pair {p,q} of points with wanted(p,q) lies in exactly one block, every other pair in none."""
    points = sorted(points)
    inside = set(points)
    cnt = pair_counts(blocks)
    for key in cnt:
        need(key[0] in inside and key[1] in inside, what + ": point outside the point set")
    total = 0
    for p, q in combinations(points, 2):
        c = cnt.get((p, q), 0)
        need(c == (1 if wanted(p, q) else 0), "%s: pair %r,%r covered %d times" % (what, p, q, c))
        total += 1
    need(len(set(map(lambda b: tuple(sorted(b)), blocks))) == len(blocks), what + ": repeated block")
    return total


# ---------------------------------------------------------------- 1. PBD(75, {5,7})
def pbd75():
    blocks = []
    for seed in SEEDS75:
        for s in range(25):
            blocks.append(tuple(sorted((x // 25) * 25 + (x % 25 + s) % 25 for x in seed)))
    # difference keys, as in the proof: (layer, layer, difference) for ordered pairs
    keys = {}
    for seed in SEEDS75:
        for a in seed:
            for b in seed:
                if a != b:
                    k = (a // 25, b // 25, (b % 25 - a % 25) % 25)
                    keys[k] = keys.get(k, 0) + 1
    wanted = {(i, j, d) for i in range(3) for j in range(3) for d in range(25) if (i != j or d != 0)}
    need(set(keys) == wanted and all(v == 1 for v in keys.values()) and len(wanted) == 222,
         "the 222 difference keys do not each occur once")
    sizes = sorted(len(b) for b in blocks)
    need(sizes.count(7) == 25 and sizes.count(5) == 225 and len(blocks) == 250, "PBD block sizes")
    n = exact(range(75), blocks, lambda p, q: True, "PBD(75)")
    need(n == 2775, "PBD pair total")
    return blocks


# ---------------------------------------------------------------- 2. delete point 74
def master74(blocks):
    groups = [tuple(x for x in b if x != 74) for b in blocks if 74 in b]
    lines = [b for b in blocks if 74 not in b]
    need(sorted(len(gp) for gp in groups) == [4] * 11 + [6] * 5, "group sizes are not 4^11 6^5")
    need(sorted(len(b) for b in lines) == [5] * 214 + [7] * 20, "line sizes are not 214 fives, 20 sevens")
    owner = {}
    for gi, gp in enumerate(groups):
        for x in gp:
            need(x not in owner, "groups overlap")
            owner[x] = gi
    need(sorted(owner) == list(range(74)), "groups do not partition the 74 rows")
    exact(range(74), lines, lambda p, q: owner[p] != owner[q], "{5,7}-GDD of type 4^11 6^5")
    return groups, lines


# ---------------------------------------------------------------- 3. local schedules, in (row, column)
def grid5():
    full = [[0] + r for r in DM]                     # put the zero column back for the test
    for r1, r2 in combinations(range(5), 2):
        diffs = sorted((full[r1][c] - full[r2][c]) % W for c in range(W))
        need(diffs == list(range(W)), "not a difference matrix (rows %d,%d)" % (r1, r2))
    out = []
    for c in range(14):
        for t in range(W):
            out.append(tuple((r, (DM[r][c] + t) % W) for r in range(5)))
    return out


def grid7():
    rho = {0: 1, 1: 2, 2: 0, 3: 3, 4: 4}

    def rho_pow(a, i):
        for _ in range(i):
            a = rho[a]
        return a

    out = []
    for st in GRID7_STARTERS:
        cells = [(x // W, (x % W) // 3, (x % W) % 3) for x in st]      # (row, a, b), column = 3a+b
        for i in range(3):
            for s in range(7):
                for t in range(3):
                    out.append(tuple(((pow(2, i, 7) * r + s) % 7, 3 * rho_pow(a, i) + (b + t) % 3)
                                     for r, a, b in cells))
    return out


def fill4():
    bibd = [tuple(sorted((x + t) % 61 for x in base)) for base in DF61 for t in range(61)]
    exact(range(61), bibd, lambda p, q: True, "(61,5,1) design")
    cols = sorted(tuple(sorted(x for x in b if x != 0)) for b in bibd if 0 in b)
    need(len(cols) == W and all(len(c) == 4 for c in cols), "fill4 columns")
    cell = {}
    for j, col in enumerate(cols):
        for r, x in enumerate(col):
            cell[x] = (r, j)
    need(len(cell) == 60, "fill4 relabelling")
    return [tuple(cell[x] for x in b) for b in bibd if 0 not in b]


def fill6():
    out = []
    for st in FORBES6:
        for t in range(0, 90, 2):
            out.append(tuple(divmod((x + t) % 90, W) for x in st))
    for j in range(18):
        out.append(tuple(divmod(x, W) for x in range(j, 90, 18)))
    return out


def test_local(blocks, rows, is_grid, count, what):
    need(len(blocks) == count, "%s has %d blocks, expected %d" % (what, len(blocks), count))
    pts = [(r, c) for r in range(rows) for c in range(W)]
    for b in blocks:
        need(len(b) == 5, what + ": block size")
    if is_grid:      # modified GDD: pairs in different rows AND different columns, once
        exact(pts, blocks, lambda p, q: p[0] != q[0] and p[1] != q[1], what)
    else:            # GDD with the columns as groups: pairs in different columns, once
        exact(pts, blocks, lambda p, q: p[1] != q[1], what)


# ---------------------------------------------------------------- 4. assembly (Forbes, Lemma 2.2, w = 15)
def build():
    groups, lines = master74(pbd75())
    local = {4: fill4(), 5: grid5(), 6: fill6(), 7: grid7()}
    test_local(local[4], 4, False, 168, "5-GDD of type 4^15")
    test_local(local[5], 5, True, 210, "5-MGDD of type 15^5")
    test_local(local[6], 6, False, 378, "5-GDD of type 6^15")
    test_local(local[7], 7, True, 441, "5-MGDD of type 15^7")
    out = []
    for kind, family in (("group", groups), ("line", lines)):
        for rows in family:
            rows = sorted(rows)
            for b in local[len(rows)]:
                out.append(tuple(sorted(W * rows[r] + c for r, c in b)))
    need(len(out) == 214 * 210 + 20 * 441 + 11 * 168 + 5 * 378 == 57498, "block total")
    out.sort()
    return out, groups, lines


def main():
    blocks, groups, lines = build()
    data = "".join(" ".join(map(str, b)) + "\n" for b in blocks).encode("ascii")
    sha = hashlib.sha256(data).hexdigest()
    print("PBD(75,{5,7}): 25 sevens + 225 fives, 222 difference keys once, all 2775 pairs once")
    print("master: {5,7}-GDD of type 4^11 6^5 on 74 rows, %d groups, %d lines" % (len(groups), len(lines)))
    print("local schedules tested from their definitions: 168, 210, 378, 441 blocks")
    print("rebuilt blocks:", len(blocks), "bytes:", len(data))
    print("sha256:", sha)
    if len(sys.argv) > 1:
        with open(sys.argv[1], "rb") as fh:
            other = fh.read()
        same = other == data
        print("identical to %s: %s" % (sys.argv[1], same))
        if not same:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
