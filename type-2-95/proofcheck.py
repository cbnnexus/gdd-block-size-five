#!/usr/bin/env python3
"""Checks of the intermediate statements made in PROOF95.md.

Independent of generate95.py, test95.py and verify95.py.  The existence claim
does not depend on these checks: check_gdd.py counts every pair directly.
This file only tests that the written difference argument says true things."""
import sys
from itertools import combinations

ok_all = True


def say(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print("%-4s %s %s" % ("ok" if ok else "BAD", name, extra))


# ------------------------------------------------------------------ 95
rows = [[2, 5, 21, 22, 29], [0, 1, 8, 23, 33], [0, 10, 15, 19, 28], [7, 21, 33, 36, 38]]
within = {0: [], 1: []}
cross = []
for r in rows:
    for a, b in combinations(r, 2):
        la, xa, lb, xb = a // 21, a % 21, b // 21, b % 21
        if la == lb:
            d = (xa - xb) % 21
            within[la].append(min(d, 21 - d))
        else:
            if la > lb:
                la, xa, lb, xb = lb, xb, la, xa
            cross.append((xb - xa) % 21)
say("95 special: distances 1..10 once in each layer",
    sorted(within[0]) == list(range(1, 11)) and sorted(within[1]) == list(range(1, 11)))
say("95 special: layer0->layer1 differences 1..20 once", sorted(cross) == list(range(1, 21)))

H = [1, 10, 26]
say("95: H is a subgroup of order 3 mod 37", sorted({(a * b) % 37 for a in H for b in H}) == H)


def rep_pm(d):
    return min(min((d * h) % 37, (-d * h) % 37) for h in H)


def rep_dir(d):
    return min((d * h) % 37 for h in H)


def signatures(points):
    """points: list of (layer, x).  Returns list of signature tuples."""
    out = []
    for (i, x), (j, y) in combinations(points, 2):
        if i == j:
            out.append(("W", i % 2, rep_pm((x - y) % 37)))
        elif (i - j) % 4 == 2:
            if i > j:
                i, x, j, y = j, y, i, x
            d = (y - x) % 37
            out.append(("O", i, rep_pm(d)) if d else ("Ozero", i, 0))
        else:
            if (i + 1) % 4 != j:
                i, x, j, y = j, y, i, x
            d = (y - x) % 37
            out.append(("A", i % 2, rep_dir(d)) if d else ("Azero", i, 0))
    return out


R = {1: [36, 72, 71, 21], 2: [55, 73, 52, 108], 3: [93, 22, 3, 90],
     4: [1, 76, 116, 45], 5: [6, 29, 115, 68], 6: [18, 63, 123, 65], "T": [36, 52, 93, 111]}
table = {
    "five": dict(W0=[1, 9], W1=[6], O0=[], O1=[5], A0=[], A1=[1, 18]),
    1: dict(W0=[2], W1=[1], O0=[], O1=[], A0=[5, 11, 14, 17], A1=[]),
    2: dict(W0=[], W1=[3, 5, 9], O0=[], O1=[], A0=[], A1=[5, 9, 17]),
    3: dict(W0=[3, 5], W1=[], O0=[3, 5, 6, 9], O1=[], A0=[], A1=[]),
    4: dict(W0=[], W1=[], O0=[1], O1=[3], A0=[3, 7], A1=[7, 14]),
    5: dict(W0=[6], W1=[], O0=[], O1=[1], A0=[2, 21], A1=[2, 21]),
    6: dict(W0=[], W1=[2], O0=[], O1=[6, 9], A0=[1, 6], A1=[6]),
    "T": dict(W0=[], W1=[], O0=[2], O1=[2], A0=[9, 18], A1=[3, 11]),
}


def as_table(sigs):
    t = dict(W0=[], W1=[], O0=[], O1=[], A0=[], A1=[])
    for kind, par, d in sigs:
        if kind in ("W", "O", "A"):
            t[kind + str(par)].append(d)
    return {k: sorted(v) for k, v in t.items()}


A_ = [1, 5, 1, 5]
E_ = [3, 2, 1, 0]
five_sigs = []
for i in range(4):
    pts = [(i, (A_[i] * h) % 37) for h in H] + [(E_[i], 0), ((E_[i] + 1) % 4, 0)]
    five_sigs += signatures(pts)
zeros = [s for s in five_sigs if s[0] in ("Azero", "Ozero")]
say("95: the four five-starters have exactly four zero differences, all adjacent, distinct layers",
    sorted(zeros) == [("Azero", i, 0) for i in range(4)])
# the pooled fives give 36 non-zero pair occurrences = six orbits of size six
t5 = as_table(five_sigs)
t5set = {k: sorted(set(v)) for k, v in t5.items()}
# (every class of signatures under the six maps has six members, also for A:
#  two source layers of the same parity times three differences in dH)
mult_ok = all(t5[k].count(d) == 6 for k in t5 for d in set(t5[k])) and \
    sum(len(v) for v in t5.values()) == 36
say("95: row 'five' of the difference table", t5set == {k: sorted(v) for k, v in table["five"].items()},
    str(t5set))
say("95: pooled fives hit each of their signatures a full orbit's worth", mult_ok)
for key in (1, 2, 3, 4, 5, 6, "T"):
    pts = [(e // 37, e % 37) for e in R[key]]
    t = as_table(signatures(pts))
    say("95: row %s of the difference table" % key,
        t == {k: sorted(v) for k, v in table[key].items()}, str(t) if t != table[key] else "")
for col, full in (("W0", [1, 2, 3, 5, 6, 9]), ("W1", [1, 2, 3, 5, 6, 9]), ("O0", [1, 2, 3, 5, 6, 9]),
                  ("O1", [1, 2, 3, 5, 6, 9]), ("A0", [1, 2, 3, 5, 6, 7, 9, 11, 14, 17, 18, 21]),
                  ("A1", [1, 2, 3, 5, 6, 7, 9, 11, 14, 17, 18, 21])):
    got = sorted(d for row in table.values() for d in row[col])
    say("95: column %s is a partition of the coset representatives" % col, got == full)
say("95: W/O reps are all classes of +-dH", sorted({rep_pm(d) for d in range(1, 37)}) == [1, 2, 3, 5, 6, 9])
say("95: A reps are all classes of dH",
    sorted({rep_dir(d) for d in range(1, 37)}) == [1, 2, 3, 5, 6, 7, 9, 11, 14, 17, 18, 21])

# first class before / after the three shifts
before = {i: [] for i in range(4)}
after = {i: [] for i in range(4)}
shift = {1: 1, 2: 19, 3: 18}
for k in range(1, 7):
    for b in (0, 2):
        for h in H:
            for e in R[k]:
                i, x = (e // 37 + b) % 4, (h * (e % 37)) % 37
                before[i].append(x)
                s = shift.get(k, 0) if (b, h) == (0, 1) else 0
                after[i].append((x + s) % 37)
say("95: before the shifts the 36 fours use each nonzero position once per layer",
    all(sorted(before[i]) == list(range(1, 37)) for i in range(4)))
missing = [sorted(set(range(37)) - set(after[i])) for i in range(4)]
say("95: after the shifts each layer misses exactly one position, with no repeats",
    all(len(after[i]) == 36 and len(set(after[i])) == 36 for i in range(4)), str(missing))
say("95: T fills the missing positions 36,15,19,0",
    missing == [[36], [15], [19], [0]] and [e % 37 for e in R["T"]] == [36, 15, 19, 0]
    and [e // 37 for e in R["T"]] == [0, 1, 2, 3])

# ------------------------------------------------------------------ end
print("ALL PROOF STATEMENTS OK" if ok_all else "SOME PROOF STATEMENT FAILED")
sys.exit(0 if ok_all else 1)
