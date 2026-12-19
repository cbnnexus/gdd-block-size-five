#!/usr/bin/env python3
"""Independent reconstruction of the 5-GDD of type 2^115 from the prose recipe
in PROOF115.md.

Written from the prose and the numeric tables only; generate115.py was not
read.  The rebuilt schedule is (1) checked from the definition with
check_gdd.check and (2) compared, as a set of blocks, with blocks115.txt.  The
intermediate claims of the proof (the sub-design on the special points, the
parallel classes of fours) are tested as well.

Usage: python rebuild_check.py [dir]   (dir holds blocks115.txt; default: the
                                        folder of this script)
"""
import os
import sys
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_gdd  # my own checker

CASES = []   # (n, builder, list of special points)


# --------------------------------------------------------------- n = 115
SMALL = [[0, 8, 26, 30, 37], [8, 16, 17, 25, 27], [0, 2, 33, 41, 42], [1, 5, 12, 25, 33]]
CORE = [[0, 1, 4, 24, 30], [0, 2, 14, 21, 33], [0, 13, 15, 25, 26], [0, 11, 17, 32, 34],
        [9, 18, 23, 31, 34], [0, 10, 18, 28], [0, 16, 22, 27]]
ARR_A = [[9, 22, 28, 36], [10, 24, 29, 37], [11, 23, 30, 41], [9, 25, 32, 42], [10, 20, 34, 43],
         [11, 24, 27, 44], [9, 18, 33, 43], [10, 22, 35, 44], [11, 26, 28, 39]]
ARR_B = [[0, 2, 28, 42], [15, 22, 32, 37], [10, 21, 31, 44], [5, 17, 24, 30], [3, 14, 18, 25],
         [4, 12, 16, 36], [7, 23, 29, 33], [9, 26, 38, 43], [11, 13, 19, 35]]
ARR_C = [[0, 3, 10, 42], [11, 24, 36, 41], [6, 20, 27, 31], [8, 18, 32, 37], [7, 12, 40, 44],
         [19, 22, 30, 43], [2, 5, 25, 39], [1, 16, 26, 29], [4, 17, 23, 33]]
PI = [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 3, 6, 1, 4, 7, 2, 5, 8],
      [1, 0, 8, 4, 3, 2, 7, 6, 5], [8, 1, 0, 3, 2, 4, 7, 6, 5]]
F = [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 3, 4, 4, 3, 2, 1, 3, 4],
     [3, 1, 3, 1, 2, 4, 3, 1, 1], [4, 4, 2, 3, 1, 3, 2, 4, 3]]
M = [1, 2, 4, 2]
S = [0, 1, 0, 1]


def f9_add(p, q):
    return (p % 3 + q % 3) % 3 + 3 * ((p // 3 + q // 3) % 3)


def f9_mul(p, q):
    # (a + b w)(c + d w), w^2 = -1
    a, b, c, d = p % 3, p // 3, q % 3, q // 3
    return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)


def build115():
    info = {}
    blocks = []

    def sp(q):
        l, r = divmod(q, 25)
        u, v = divmod(r, 5)
        return 90 + 115 * l + 5 * u + v

    special = []
    for row in SMALL:
        for a in range(5):
            for b in range(5):
                blk = []
                for q in row:
                    l, r = divmod(q, 25)
                    u, v = divmod(r, 5)
                    blk.append(sp(25 * l + 5 * ((u + a) % 5) + (v + b) % 5))
                special.append(blk)
    for l in range(2):
        for m in (0, 1):
            for b in range(5):
                special.append([sp(25 * l + 5 * u + (m * u + b) % 5) for u in range(5)])
    blocks += special
    info["special_blocks"] = len(special)

    def op(i, c, y):
        return 115 * (i % 2) + 45 * (i // 2) + 9 * (c % 5) + (y % 9)

    ordinary5 = []
    core_classes = []
    for ri, row in enumerate(CORE):
        cl = []
        for c in range(5):
            for t in range(9):
                pts = [(e // 9, c, (e % 9 + t) % 9) for e in row]
                cl.append(pts)
        if len(row) == 5:
            ordinary5 += [[op(*p) for p in pts] for pts in cl]
        else:
            core_classes.append(cl)
    for i in (1, 2, 3):
        for y in range(9):
            ordinary5.append([op(i, c, y) for c in range(5)])
    blocks += ordinary5
    info["ordinary_fives"] = len(ordinary5)

    arrays = [ARR_A, ARR_B, ARR_C, ARR_B]

    def inside(k, c):
        fours = []
        for i in range(4):
            if i == 0:
                use = [(r, t) for r in range(3 * k, 3 * k + 3) for t in range(3)]
            else:
                use = [(r, k) for r in range(9)]
            for r, t in use:
                four = []
                for e in arrays[i][r]:
                    d, z = divmod(e, 9)
                    four.append((i, (c + d - S[i]) % 5, (M[i] * (z + 3 * t)) % 9))
                fours.append(four)
        return fours

    slopes = [0, 1, 3, 4]          # 0, 1, w, 1+w with a+3b <-> a+bw

    def across(k, j, c):
        fours = []
        for x in range(9):
            four = []
            for i in range(4):
                arg = f9_add(x, f9_mul(slopes[i], k))
                four.append((i, (c + j * F[i][x]) % 5, (M[i] * PI[i][arg]) % 9))
            fours.append(four)
        return fours

    classes = list(core_classes)
    for k in range(9):
        for j in range(1, 5):
            if k < 3 and j == 1:
                for c in range(5):
                    classes.append(across(k, j, c) + inside(k, c))
            else:
                cl = []
                for c in range(5):
                    cl += across(k, j, c)
                classes.append(cl)
    info["classes"] = len(classes)
    allpts = sorted(op(i, c, y) for i in range(4) for c in range(5) for y in range(9))
    bad = 0
    for cl in classes:
        pts = sorted(op(*p) for four in cl for p in four)
        if pts != allpts or len(cl) != 45:
            bad += 1
    info["classes_not_partitions"] = bad
    for q, cl in enumerate(classes):
        for four in cl:
            blocks.append([op(*p) for p in four] + [sp(q)])
    return blocks, info


CASES.append((115, build115, list(range(90, 115)) + list(range(205, 230))))


# ------------------------------------------------------------ common
def subdesign_ok(n, blocks, special):
    """The blocks lying wholly inside the special set must be a 5-GDD of
    type 2^(|special|/2) on it; every other block must meet it in <= 1 point."""
    sset = set(special)
    inside = [b for b in blocks if set(b) <= sset]
    meets = sorted({len(set(b) & sset) for b in blocks})
    cnt = {}
    for b in inside:
        for p in combinations(sorted(b), 2):
            cnt[p] = cnt.get(p, 0) + 1
    ok = True
    for a, b in combinations(sorted(sset), 2):
        want = 0 if (b - a) == n else 1
        if cnt.get((a, b), 0) != want:
            ok = False
    return ok, len(inside), meets


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    allok = True
    for n, build, special in CASES:
        blocks, info = build()
        errors, stats = check_gdd.check(n, [(i + 1, b) for i, b in enumerate(blocks)])
        with open(os.path.join(d, "blocks%d.txt" % n), "rb") as f:
            text = f.read().decode("ascii")
        fblocks, perr = check_gdd.parse(text)
        mine = {frozenset(b) for b in blocks}
        theirs = {frozenset(b) for _, b in fblocks}
        sub_ok, sub_blocks, meets = subdesign_ok(n, blocks, special)
        print("n=%d rebuilt from prose: %d blocks; %s" % (n, len(blocks), info))
        print("   definition check on rebuilt schedule:", "PASS" if not errors else errors)
        print("   stats:", stats)
        print("   sub-design on the %d special points: %s (%d blocks inside; "
              "other blocks meet it in %s points)" % (len(special), sub_ok, sub_blocks, meets))
        print("   same block set as blocks%d.txt: %s (mine-only %d, file-only %d)"
              % (n, mine == theirs, len(mine - theirs), len(theirs - mine)))
        if errors or perr or mine != theirs or not sub_ok or info["classes_not_partitions"]:
            allok = False
    print("ALL OK" if allok else "SOMETHING FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
