#!/usr/bin/env python3
"""Independent reconstruction of the 5-GDD of type 2^95 from the prose recipe
in PROOF95.md.

Written from the prose and the numeric tables only; generate95.py was not
read.  The rebuilt schedule is (1) checked from the definition with
check_gdd.check and (2) compared, as a set of blocks, with blocks95.txt.  The
intermediate claims of the proof (the sub-design on the special points, the
parallel classes of fours) are tested as well.

Usage: python rebuild_check.py [dir]   (dir holds blocks95.txt; default: the
                                        folder of this script)
"""
import os
import sys
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_gdd  # my own checker

CASES = []   # (n, builder, list of special points)


# ---------------------------------------------------------------- n = 95
def build95():
    info = {}
    blocks = []
    # special points q = 21 l + x  ->  74 + 95 l + x
    def sp(q):
        l, x = divmod(q, 21)
        return 74 + 95 * l + x
    rows = [[2, 5, 21, 22, 29], [0, 1, 8, 23, 33], [0, 10, 15, 19, 28], [7, 21, 33, 36, 38]]
    special_blocks = []
    for r in rows:
        for s in range(21):
            special_blocks.append([sp(21 * (q // 21) + (q % 21 + s) % 21) for q in r])
    blocks += special_blocks
    info["special_blocks"] = len(special_blocks)

    # ordinary points (i, x), i mod 4, x mod 37
    def op(i, x):
        i %= 4
        x %= 37
        return 95 * (i // 2) + 37 * (i % 2) + x
    H = [1, 10, 26]
    A = [1, 5, 1, 5]
    E = [3, 2, 1, 0]
    fives = []
    for i in range(4):
        for t in range(37):
            fives.append([op(i, t + A[i] * h) for h in H] + [op(E[i], t), op(E[i] + 1, t)])
    blocks += fives
    info["ordinary_fives"] = len(fives)

    R = {1: [36, 72, 71, 21], 2: [55, 73, 52, 108], 3: [93, 22, 3, 90],
         4: [1, 76, 116, 45], 5: [6, 29, 115, 68], 6: [18, 63, 123, 65]}
    T = [36, 52, 93, 111]

    def image(row, b, h, shift=0):
        out = []
        for e in row:
            i, x = divmod(e, 37)
            out.append(((i + b) % 4, (h * x + shift) % 37))
        return out

    first = []
    idshift = {1: 1, 2: 19, 3: 18}
    for k in range(1, 7):
        for b in (0, 2):
            for h in H:
                sh = idshift.get(k, 0) if (b == 0 and h == 1) else 0
                first.append(image(R[k], b, h, sh))
    first.append(image(T, 0, 1))
    classes = []
    for t in range(37):
        classes.append([[(i, (x + t) % 37) for (i, x) in four] for four in first])
    for b in (0, 2):
        for h in H:
            if (b, h) == (0, 1):
                continue
            im = image(T, b, h)
            classes.append([[(i, (x + t) % 37) for (i, x) in im] for t in range(37)])
    info["classes"] = len(classes)
    # every class must partition the 148 ordinary points
    allpts = sorted(op(i, x) for i in range(4) for x in range(37))
    bad = 0
    for cl in classes:
        pts = sorted(op(i, x) for four in cl for (i, x) in four)
        if pts != allpts or len(cl) != 37:
            bad += 1
    info["classes_not_partitions"] = bad
    for q, cl in enumerate(classes):
        for four in cl:
            blocks.append([op(i, x) for (i, x) in four] + [sp(q)])
    return blocks, info


CASES.append((95, build95, list(range(74, 95)) + list(range(169, 190))))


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
