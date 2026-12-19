#!/usr/bin/env python3
"""Checks of the intermediate statements made in PROOF115.md.

Independent of generate115.py, test115.py and verify115.py.  The existence claim
does not depend on these checks: check_gdd.py counts every pair directly.
This file only tests that the written difference argument says true things."""
import sys
from itertools import combinations

ok_all = True


def say(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print("%-4s %s %s" % ("ok" if ok else "BAD", name, extra))


# ------------------------------------------------------------------ 115
SMALL = [[0, 8, 26, 30, 37], [8, 16, 17, 25, 27], [0, 2, 33, 41, 42], [1, 5, 12, 25, 33]]
cross = []
inl = {0: [], 1: []}
for r in SMALL:
    for a, b in combinations(r, 2):
        la, ua, va = a // 25, (a % 25) // 5, a % 5
        lb, ub, vb = b // 25, (b % 25) // 5, b % 5
        if la != lb:
            if la > lb:
                ua, va, ub, vb = ub, vb, ua, va
            cross.append(((ub - ua) % 5, (vb - va) % 5))
        else:
            inl[la].append(((ub - ua) % 5, (vb - va) % 5))
            inl[la].append(((ua - ub) % 5, (va - vb) % 5))
nonzero = sorted((a, b) for a in range(5) for b in range(5) if (a, b) != (0, 0))
want16 = sorted((a, b) for a in range(5) for b in range(5) if b != 0 and b != a)
say("115 special: layer0->layer1 differences are the 24 nonzero vectors once", sorted(cross) == nonzero)
say("115 special: in each layer both orientations give the 16 vectors with b!=0, b!=a once",
    sorted(inl[0]) == want16 and sorted(inl[1]) == want16)
lines = sorted({(a, (m * a) % 5) for m in (0, 1) for a in range(1, 5)})
say("115 special: the two line slopes give the other 8 nonzero differences",
    sorted(set(nonzero) - set(want16)) == lines)

CORE = [[0, 1, 4, 24, 30], [0, 2, 14, 21, 33], [0, 13, 15, 25, 26], [0, 11, 17, 32, 34],
        [9, 18, 23, 31, 34], [0, 10, 18, 28], [0, 16, 22, 27]]
mixed = {}
dist = {i: [] for i in range(4)}
for r in CORE:
    for a, b in combinations(r, 2):
        i, y, j, z = a // 9, a % 9, b // 9, b % 9
        if i == j:
            d = (y - z) % 9
            dist[i].append(min(d, 9 - d))
        else:
            if i > j:
                i, y, j, z = j, z, i, y
            mixed.setdefault((i, j), []).append((z - y) % 9)
partners = {(0, 1), (2, 3)}
okc = all(sorted(mixed[p]) == (list(range(1, 9)) if p in partners else list(range(9)))
          for p in combinations(range(4), 2))
say("115 core: mixed differences cover Z9 once, zero left out exactly for partner layers", okc)
say("115 core: within-layer distances 0:{1,2,3,4} 1:{2,3} 2:{1,4} 3:{2,3}",
    [sorted(dist[i]) for i in range(4)] == [[1, 2, 3, 4], [2, 3], [1, 4], [2, 3]])

ARR = dict(
    A=[[9, 22, 28, 36], [10, 24, 29, 37], [11, 23, 30, 41], [9, 25, 32, 42], [10, 20, 34, 43],
       [11, 24, 27, 44], [9, 18, 33, 43], [10, 22, 35, 44], [11, 26, 28, 39]],
    B=[[0, 2, 28, 42], [15, 22, 32, 37], [10, 21, 31, 44], [5, 17, 24, 30], [3, 14, 18, 25],
       [4, 12, 16, 36], [7, 23, 29, 33], [9, 26, 38, 43], [11, 13, 19, 35]],
    C=[[0, 3, 10, 42], [11, 24, 36, 41], [6, 20, 27, 31], [8, 18, 32, 37], [7, 12, 40, 44],
       [19, 22, 30, 43], [2, 5, 25, 39], [1, 16, 26, 29], [4, 17, 23, 33]])


def key(p, q):
    d, z, d2, z2 = p // 9, p % 9, q // 9, q % 9
    return min((z % 3, z2 % 3, (d2 - d) % 5, (z2 - z) % 9), (z2 % 3, z % 3, (d - d2) % 5, (z - z2) % 9))


def required(name):
    ks = set()
    for p, q in combinations(range(45), 2):
        d, z, d2, z2 = p // 9, p % 9, q // 9, q % 9
        cd = min((z - z2) % 9, (z2 - z) % 9)
        if name == "A":
            good = d != d2
        else:
            excl = (1, 3) if name == "B" else (1, 2)
            good = z != z2 and not (d == d2 and cd in excl)
        if good:
            ks.add(key(p, q))
    return ks


for name in "ABC":
    ks = [key(p, q) for r in ARR[name] for p, q in combinations(r, 2)]
    say("115 array %s: 54 distinct keys equal to the full required key set" % name,
        len(ks) == 54 and len(set(ks)) == 54 and set(ks) == required(name))
Mv = [1, 2, 4, 2]
say("115: scaling by M sends excluded distances {1,3} (B) to {2,3} and {1,2} (C) to {1,4}",
    sorted(min((2 * d) % 9, (-2 * d) % 9) for d in (1, 3)) == [2, 3]
    and sorted(min((4 * d) % 9, (-4 * d) % 9) for d in (1, 2)) == [1, 4])

PI = [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 3, 6, 1, 4, 7, 2, 5, 8],
      [1, 0, 8, 4, 3, 2, 7, 6, 5], [8, 1, 0, 3, 2, 4, 7, 6, 5]]
F = [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 3, 4, 4, 3, 2, 1, 3, 4],
     [3, 1, 3, 1, 2, 4, 3, 1, 1], [4, 4, 2, 3, 1, 3, 2, 4, 3]]
S = [0, 1, 0, 1]
say("115: each PI row is a permutation of 0..8", all(sorted(r) == list(range(9)) for r in PI))
say("115: at each x the four F entries are distinct mod 5",
    all(len({F[i][x] for i in range(4)}) == 4 for x in range(9)))


def fadd(p, q):
    return (p % 3 + q % 3) % 3 + 3 * ((p // 3 + q // 3) % 3)


def fmul(p, q):
    a, b, c, d = p % 3, p // 3, q % 3, q // 3
    return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)


slopes = [0, 1, 3, 4]
say("115: the four slopes are distinct field elements, and the field has no zero divisors",
    len(set(slopes)) == 4 and all(fmul(a, b) != 0 for a in range(1, 9) for b in range(1, 9)))
arrays = [ARR["A"], ARR["B"], ARR["C"], ARR["B"]]
hole_ok = True
for k in range(3):
    for c in range(5):
        for i in range(4):
            use = [(r, t) for r in range(3 * k, 3 * k + 3) for t in range(3)] if i == 0 \
                else [(r, k) for r in range(9)]
            used = set()
            n_used = 0
            for r, t in use:
                for e in arrays[i][r]:
                    used.add(((c + e // 9 - S[i]) % 5, (Mv[i] * (e % 9 + 3 * t)) % 9))
                    n_used += 1
            unused = {(cc, y) for cc in range(5) for y in range(9)} - used
            want = {((c + F[i][x]) % 5, (Mv[i] * PI[i][fadd(x, fmul(slopes[i], k))]) % 9) for x in range(9)}
            if n_used != 36 or len(used) != 36 or unused != want:
                hole_ok = False
say("115: for k=0,1,2 and every c the inside-layer fours leave exactly the j=1 transversal positions",
    hole_ok)

# ------------------------------------------------------------------ end
print("ALL PROOF STATEMENTS OK" if ok_all else "SOME PROOF STATEMENT FAILED")
sys.exit(0 if ok_all else 1)
