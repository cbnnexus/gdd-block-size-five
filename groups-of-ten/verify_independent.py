#!/usr/bin/env python3
"""Independent checker for the index-one 5-GDDs of types 10^7, 10^27, 10^39, 10^47 and 50^27.

Written separately, from the definition and from the prose of PROOF.md and
CONSTRUCTION.md, without the other programs in this folder.  It imports none of them.

Definition checked.  A 5-GDD of type g^u and index one is a set V of g*u points,
a partition of V into u groups of size g, and a collection of 5-subsets (blocks)
such that two points of the same group are in no common block and two points of
different groups are in exactly one common block.

What `check_design` does with a list of blocks:
  1. every block is five distinct integers in 0..g*u-1;
  2. the number of blocks is g^2*u*(u-1)/20;
  3. every unordered pair of points is counted over all blocks (no symmetry, no
     hashing shortcuts: a full n-by-n table);
  4. no pair is counted twice;
  5. the partition is NOT assumed: the pairs counted zero times must form u disjoint
     cliques of size g (so "never meet" is an equivalence relation with u classes of
     size g).  Only then is the stated labelling (group = label mod u) compared with it;
  6. every block meets five different groups; every point lies in g*(u-1)/4 blocks;
  7. totals: pairs once = g^2*u*(u-1)/2, pairs zero = u*g*(g-1)/2, and they add up
     to all C(g*u,2) pairs; blocks are pairwise distinct.

It then rebuilds every design with its own reading of the written recipes and requires
the same set of blocks as the text files, checks the difference tally for 27 groups,
the replacement rule for 50^27, the two small fills, and the stated anatomy of the
39- and 47-group designs.  Each file is also damaged in seven ways (among them a swap
of two people between blocks that keeps every person's total and keeps the groups in
both blocks distinct); every damaged copy must be rejected.

Usage (Python 3.9 or later, standard library only), with this file's name for FILE.py:
  python FILE.py                  run everything
  python FILE.py G U BLOCKFILE    check one block file from the definition
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


class Bad(Exception):
    pass


def read_blocks(path):
    blocks = []
    with open(path, "rb") as f:
        data = f.read()
    for ln, line in enumerate(data.split(b"\n"), 1):
        if not line.strip():
            continue
        parts = line.split()
        try:
            blocks.append(tuple(int(p) for p in parts))
        except ValueError:
            raise Bad("line %d is not integers" % ln)
    return blocks


def check_design(blocks, g, u, stated_group=None):
    """Return a dict of counts, or raise Bad with the first defect found."""
    n = g * u
    if (g * g * u * (u - 1)) % 20 or (g * (u - 1)) % 4:
        raise Bad("parameters not admissible")
    want_blocks = g * g * u * (u - 1) // 20
    if len(blocks) != want_blocks:
        raise Bad("block count %d, expected %d" % (len(blocks), want_blocks))
    cnt = bytearray(n * n)
    deg = [0] * n
    for bi, b in enumerate(blocks):
        if len(b) != 5:
            raise Bad("block %d has %d entries" % (bi, len(b)))
        for x in b:
            if not (isinstance(x, int) and 0 <= x < n):
                raise Bad("block %d has label %r out of range" % (bi, x))
        if len(set(b)) != 5:
            raise Bad("block %d repeats a point" % bi)
        for x in b:
            deg[x] += 1
        for i in range(5):
            for j in range(i + 1, 5):
                x, y = b[i], b[j]
                if cnt[x * n + y] >= 1:
                    raise Bad("pair (%d,%d) occurs twice (second time in block %d)" % (min(x, y), max(x, y), bi))
                cnt[x * n + y] += 1
                cnt[y * n + x] += 1
    # derive the "never meet" relation and require u cliques of size g
    never = []
    for x in range(n):
        row = cnt[x * n:(x + 1) * n]
        never.append(frozenset(y for y in range(n) if y != x and row[y] == 0))
    cls = {}
    for x in range(n):
        if len(never[x]) != g - 1:
            raise Bad("point %d misses %d other points, expected %d" % (x, len(never[x]), g - 1))
        c = frozenset(never[x] | {x})
        cls[x] = c
    classes = set(cls.values())
    for x in range(n):
        for y in never[x]:
            if cls[y] != cls[x]:
                raise Bad("never-meet relation is not transitive at %d,%d" % (x, y))
    if len(classes) != u or any(len(c) != g for c in classes):
        raise Bad("uncovered pairs do not form %d cliques of size %d" % (u, g))
    if sum(len(c) for c in classes) != n:
        raise Bad("classes do not partition the points")
    if stated_group is not None:
        for c in classes:
            if len({stated_group(x) for x in c}) != 1:
                raise Bad("stated grouping disagrees with the uncovered pairs")
        if len({stated_group(x) for x in range(n)}) != u:
            raise Bad("stated grouping does not have %d groups" % u)
    for bi, b in enumerate(blocks):
        if len({cls[x] for x in b}) != 5:
            raise Bad("block %d has two points of one group" % bi)
    want_deg = g * (u - 1) // 4
    for x in range(n):
        if deg[x] != want_deg:
            raise Bad("point %d lies in %d blocks, expected %d" % (x, deg[x], want_deg))
    once = zero = other = 0
    for x in range(n):
        row = cnt[x * n:(x + 1) * n]
        for y in range(x + 1, n):
            v = row[y]
            if v == 1:
                once += 1
            elif v == 0:
                zero += 1
            else:
                other += 1
    want_once = g * g * u * (u - 1) // 2
    want_zero = u * g * (g - 1) // 2
    if other or once != want_once or zero != want_zero or once + zero != n * (n - 1) // 2:
        raise Bad("pair totals once=%d zero=%d other=%d" % (once, zero, other))
    if len({tuple(sorted(b)) for b in blocks}) != len(blocks):
        raise Bad("repeated block")
    return {"points": n, "blocks": len(blocks), "degree": want_deg, "pairs_once": once,
            "pairs_zero": zero, "all_pairs": n * (n - 1) // 2}


# ---------------------------------------------------------------- damage tests

def damaged_versions(blocks, g, u):
    """Yield (name, damaged list).  Every one must be rejected."""
    n = g * u
    B = [tuple(b) for b in blocks]
    yield "drop last block", B[:-1]
    yield "duplicate first block, drop last", [B[0]] + B[:-1]
    b0 = list(B[0])
    b0[0] = (b0[0] + u) % n if (b0[0] + u) % n not in b0 else (b0[0] + 2 * u) % n
    yield "replace a point by a group-mate", [tuple(b0)] + B[1:]
    b1 = list(B[1]); b1[4] = n
    yield "label out of range", [B[0], tuple(b1)] + B[2:]
    b2 = list(B[2]); b2[1] = b2[0]
    yield "repeated point in a block", B[:2] + [tuple(b2)] + B[3:]
    # count-preserving swap: two blocks, exchange one point of each; all point
    # totals and the block count stay the same.  Choose so groups stay distinct
    # in both blocks, which is the hardest version to notice.
    done = False
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            if set(B[i]) & set(B[j]):
                continue
            for x in B[i]:
                for y in B[j]:
                    ni = [y if t == x else t for t in B[i]]
                    nj = [x if t == y else t for t in B[j]]
                    if len({t % u for t in ni}) == 5 and len({t % u for t in nj}) == 5:
                        C = list(B); C[i] = tuple(ni); C[j] = tuple(nj)
                        yield "swap two people between blocks %d and %d (totals kept, groups kept distinct)" % (i, j), C
                        done = True
                        break
                if done:
                    break
            if done:
                break
        if done:
            break
    if not done:
        raise Bad("could not build the swap test")
    # same-group swap inside one pair of blocks: exchange x in block i with a
    # group-mate y in block j (keeps totals per group and per block shape)
    done = False
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            for x in B[i]:
                for y in B[j]:
                    if x != y and x % u == y % u:
                        ni = [y if t == x else t for t in B[i]]
                        nj = [x if t == y else t for t in B[j]]
                        C = list(B); C[i] = tuple(ni); C[j] = tuple(nj)
                        yield "swap two group-mates between blocks %d and %d" % (i, j), C
                        done = True
                        break
                if done:
                    break
            if done:
                break
        if done:
            break


def run_damage(blocks, g, u):
    names = []
    for name, dmg in damaged_versions(blocks, g, u):
        try:
            check_design(dmg, g, u, lambda x: x % u)
        except Bad as e:
            names.append((name, str(e)))
            continue
        raise Bad("DAMAGE NOT DETECTED: " + name)
    return names


# ------------------------------------------------- recipes, written from the prose

def recipe_27():
    """PROOF.md: points 135*l+x; 15 rows, plus rows 5..15 under (l,x)->(1-l,109x); 135 shifts."""
    rows = []
    with open(os.path.join(HERE, "start27.txt")) as f:
        for line in f:
            if line.strip():
                rows.append([int(t) for t in line.split()])
    if len(rows) != 15:
        raise Bad("start27.txt should have 15 rows")
    def refl(p):
        l, x = divmod(p, 135)
        return 135 * (1 - l) + (109 * x) % 135
    base = [list(r) for r in rows] + [[refl(p) for p in r] for r in rows[4:15]]
    if len(base) != 26:
        raise Bad("expected 26 base rows")
    out = []
    for r in base:
        for t in range(135):
            out.append(tuple(sorted(135 * (p // 135) + (p % 135 + t) % 135 for p in r)))
    return out, base


def difference_tally_27(base):
    """The hand argument of PROOF.md: pure differences 1..67 except 27,54 once in each
    layer; mixed differences 1..134 except multiples of 27 once."""
    pure = {0: [], 1: []}
    mixed = []
    for r in base:
        for p, q in itertools.combinations(r, 2):
            lp, xp = divmod(p, 135)
            lq, xq = divmod(q, 135)
            if lp == lq:
                d = (xp - xq) % 135
                pure[lp].append(min(d, 135 - d))
            else:
                if lp == 1:
                    d = (xp - xq) % 135
                else:
                    d = (xq - xp) % 135
                mixed.append(d)
    want_pure = sorted(d for d in range(1, 68) if d % 27)
    want_mixed = sorted(d for d in range(1, 135) if d % 27)
    if sorted(pure[0]) != want_pure or sorted(pure[1]) != want_pure or sorted(mixed) != want_mixed:
        raise Bad("difference tally for 27 groups fails")
    return len(pure[0]), len(pure[1]), len(mixed)


def inflate5(blocks, n):
    """Forbes Lemma 2.1 with a TD(5,5): x_i -> x_i + n*((a+b*i) mod 5)."""
    out = []
    for b in blocks:
        s = sorted(b)
        for a in range(5):
            for c in range(5):
                out.append(tuple(sorted(s[i] + n * ((a + c * i) % 5) for i in range(5))))
    return out


def check_inflation_rule(small, big, n):
    """Every big block projects (mod n) onto a small block, each small block gets exactly
    25 lifts, and the 25 lifts of a block form a transversal design: any two positions
    with any two copy numbers occur together exactly once."""
    small_set = {tuple(sorted(b)) for b in small}
    lifts = {}
    for b in big:
        proj = tuple(sorted(x % n for x in b))
        if proj not in small_set:
            raise Bad("a block of the inflated design does not project to a block")
        lifts.setdefault(proj, []).append(b)
    if len(lifts) != len(small_set):
        raise Bad("some block has no lift")
    for proj, L in lifts.items():
        if len(L) != 25:
            raise Bad("block with %d lifts" % len(L))
        seen = set()
        for b in L:
            copy = {x % n: x // n for x in b}
            if len(copy) != 5:
                raise Bad("lift repeats a point")
            for i in range(5):
                for k in range(i + 1, 5):
                    key = (i, k, copy[proj[i]], copy[proj[k]])
                    if key in seen:
                        raise Bad("two lifts agree in two positions")
                    seen.add(key)
        if len(seen) != 10 * 25:
            raise Bad("lifts are not a transversal design")
    return len(lifts)


def a4c5():
    perms = []
    for p in itertools.permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        if inv % 2 == 0:
            perms.append(p)
    perms.sort()
    if len(perms) != 12:
        raise Bad("A4 should have 12 elements")
    idx = {p: i for i, p in enumerate(perms)}
    def mul(x, y):
        px, tx = divmod(x, 5)
        py, ty = divmod(y, 5)
        comp = tuple(perms[px][perms[py][i]] for i in range(4))  # right operand first
        return 5 * idx[comp] + (tx + ty) % 5
    return mul


def recipe_7():
    """CONSTRUCTION.md, 'Seven groups'."""
    mul = a4c5()
    pairs = [(0, 11), (1, 5), (2, 7), (3, 8), (4, 9), (6, 10)]
    label = {}
    for gi, pr in enumerate(pairs):
        members = sorted(5 * p + t for p in pr for t in range(5))
        for h, name in enumerate(members):
            label[name] = gi + 7 * h
    if len(label) != 60:
        raise Bad("temporary names do not cover 60 points")
    A = [0, 5, 11, 24, 41]
    F = [[0, 15, 37, 47], [0, 7, 23, 30], [0, 8, 19, 38]]
    table = """1/8 1/2 1/5
0/0 2/5 2/1
2/2 2/7 0/1
2/3 0/4 2/8
1/6 1/3 1/9
2/6 2/10 0/8
2/4 0/5 2/9
2/0 0/2 2/11
1/0 1/10 1/7
1/4 1/1 1/11"""
    blocks = []
    for x in range(60):
        blocks.append(tuple(sorted(label[mul(x, a)] for a in A)))
    fours_used = []
    for h, line in enumerate(table.split("\n")):
        cover = []
        for cell in line.split():
            k, p = (int(t) for t in cell.split("/"))
            for t in range(5):
                four = frozenset(mul(5 * p + t, f) for f in F[k])
                if len(four) != 4:
                    raise Bad("degenerate four")
                fours_used.append(four)
                cover.extend(four)
                blocks.append(tuple(sorted([label[y] for y in four] + [6 + 7 * h])))
        if sorted(cover) != list(range(60)):
            raise Bad("row %d of the table is not a partition of the sixty points" % h)
    all_fours = {frozenset(mul(x, f) for f in Fk) for Fk in F for x in range(60)}
    if len(all_fours) != 150 or set(fours_used) != all_fours or len(fours_used) != 150:
        raise Bad("the table does not use each distinct translated four once")
    return blocks


def fill9():
    rows = [[0, 14, 66, 69, 76], [0, 49, 73, 74, 89], [0, 3, 46, 60, 68], [0, 48, 50, 61, 67]]
    def img(p):
        l, x = divmod(p, 45)
        return 45 * (1 - l) + (19 * x) % 45
    base = rows + [[img(p) for p in r] for r in rows]
    return [tuple(sorted(45 * (p // 45) + (p % 45 + t) % 45 for p in r)) for r in base for t in range(45)]


def fill11():
    """Ling (1996) Lemma 18 as transcribed in CONSTRUCTION.md: 55*l + 11*y + z."""
    rows = [[0, 61, 62, 74, 80], [0, 73, 76, 83, 92], [0, 67, 79, 81, 107], [0, 17, 64, 84, 98],
            [0, 21, 30, 56, 59], [0, 3, 18, 57, 63], [0, 2, 28, 87, 95], [0, 1, 32, 71, 101],
            [0, 5, 14, 29, 94], [0, 7, 23, 49, 97]]
    out = []
    for r in rows:
        for a in range(5):
            for b in range(11):
                blk = []
                for p in r:
                    l, rest = divmod(p, 55)
                    y, z = divmod(rest, 11)
                    blk.append(55 * l + 11 * ((y + a) % 5) + (pow(4, a, 11) * z + b) % 11)
                out.append(tuple(sorted(blk)))
    return out


def structure_big(blocks, m, s, seven, fill):
    """The claimed anatomy of the 39- and 47-group schedules, read off the file itself.

    u = 6m+s; groups 6c..6c+5 form cluster c; groups 6m..6m+s-1 are special; S = 6m.
    (a) blocks inside cluster c plus S are exactly the seven-group design, relabelled;
    (b) blocks inside the special groups are exactly the s-group fill, relabelled;
    (c) every other block has one special point outside S and four ordinary points in
        four different clusters, and for each such special point its fours partition
        all 60m ordinary points (a parallel class);
    (d) the fours alone cover each pair of ordinary points in different clusters once
        and no pair inside a cluster: a resolvable 4-GDD of type 60^m."""
    u = 6 * m + s
    S = 6 * m
    seven_set = {tuple(sorted(b)) for b in seven}
    fill_set = {tuple(sorted(b)) for b in fill}
    grp = lambda x: x % u
    local = {c: [] for c in range(m)}
    special = []
    cross = []
    for b in blocks:
        gs = [grp(x) for x in b]
        ordinary = [x for x in b if grp(x) < S]
        clusters = {grp(x) // 6 for x in ordinary}
        if not ordinary:
            special.append(b)
        elif len(clusters) == 1 and all(g_ < S or g_ == S for g_ in gs):
            local[next(iter(clusters))].append(b)
        else:
            cross.append(b)
    for c in range(m):
        def to7(x, c=c):
            g_, h = x % u, x // u
            return (6 if g_ == S else g_ - 6 * c) + 7 * h
        got = {tuple(sorted(to7(x) for x in b)) for b in local[c]}
        if len(local[c]) != 210 or got != seven_set:
            raise Bad("cluster %d with S is not the seven-group design" % c)
    got = {tuple(sorted((x % u - S) + s * (x // u) for x in b)) for b in special}
    if len(special) != len(fill_set) or got != fill_set:
        raise Bad("special groups do not carry the stated fill")
    classes = {}
    n_ord = 60 * m
    def ord_id(x):
        return (x % u) * 10 + x // u          # 0..60m-1, cluster = id // 60
    paircnt = bytearray(n_ord * n_ord)
    for b in cross:
        sp = [x for x in b if grp(x) >= S]
        od = [x for x in b if grp(x) < S]
        if len(sp) != 1 or grp(sp[0]) == S or len(od) != 4:
            raise Bad("a cross block is not four ordinary points plus one special point outside S")
        if len({grp(x) // 6 for x in od}) != 4:
            raise Bad("a cross block has two points in one cluster")
        classes.setdefault(sp[0], []).extend(od)
        ids = [ord_id(x) for x in od]
        for i in range(4):
            for j in range(i + 1, 4):
                paircnt[ids[i] * n_ord + ids[j]] += 1
                paircnt[ids[j] * n_ord + ids[i]] += 1
    if len(classes) != 10 * (s - 1):
        raise Bad("expected %d parallel classes" % (10 * (s - 1)))
    all_ord = sorted(x for x in range(10 * u) if grp(x) < S)
    for sp, pts in classes.items():
        if sorted(pts) != all_ord:
            raise Bad("the fours on special point %d do not partition the ordinary points" % sp)
    for i in range(n_ord):
        for j in range(n_ord):
            want = 0 if i // 60 == j // 60 else 1
            if paircnt[i * n_ord + j] != want:
                raise Bad("cross-cluster fours are not a 4-GDD of type 60^%d" % m)
    return {"local": sum(len(v) for v in local.values()), "special": len(special), "cross": len(cross),
            "classes": len(classes)}


def _gf4_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return (1, 2, 3)[((a - 1) + (b - 1)) % 3]      # 1, 2, 3 are w^0, w^1, w^2


def classes12(m):
    """CONSTRUCTION.md, 'Parallel classes between clusters': classes of fours on m
    clusters of twelve, each four a list of (cluster, x) in the stated order."""
    out = []
    if m == 5:
        for a in range(4):
            for b in range(4):
                cl = []
                for j in range(5):
                    for k in range(3):
                        four = []
                        for i in range(5):
                            if i == j:
                                continue
                            L = (a ^ _gf4_mul(i, b)) if i < 4 else b
                            rank = [c for c in range(5) if c != i].index(j)
                            d = (i ^ j) if (i < 4 and j < 4) else 1
                            h = (k + (d - 1)) % 3
                            four.append((i, (L ^ rank) + 4 * h))
                        cl.append(four)
                out.append(cl)
    elif m == 6:
        table = [((1, 2, 3, 4), (0, 1, 2, 8)), ((1, 2, 3, 4), (3, 8, 8, 3)),
                 ((0, 2, 3, 5), (1, 6, 9, 0)), ((0, 2, 3, 5), (2, 3, 7, 1)),
                 ((0, 1, 4, 5), (0, 2, 5, 10)), ((0, 1, 4, 5), (3, 9, 10, 3))]
        for t in range(5):
            for r in range(4):
                cl = []
                for cs, xs in table:
                    for p in range(3):
                        four = []
                        for c, x in zip(cs, xs):
                            v, h = x % 4, x // 4
                            H = (h + p) % 3
                            winv = (1, 3, 2)[H]                 # w^(-H)
                            four.append(((c + t) % 5 if c < 5 else 5, (v ^ _gf4_mul(r, winv)) + 4 * H))
                        cl.append(four)
                out.append(cl)
    else:
        raise Bad("only five or six clusters")
    return out


def recipe_big(m, s, seven, fill, special_order="member_then_group"):
    """The whole 39- or 47-group schedule from the prose of CONSTRUCTION.md."""
    u = 6 * m + s
    S = 6 * m
    blocks = []
    for c in range(m):
        for b in seven:
            blk = []
            for x in b:
                gi, h = x % 7, x // 7
                blk.append((S if gi == 6 else 6 * c + gi) + u * h)
            blocks.append(tuple(sorted(blk)))
    for b in fill:
        blocks.append(tuple(sorted((S + x % s) + u * (x // s) for x in b)))
    small = classes12(m)
    for cl in small:                                   # every small class is a partition
        if sorted(pt for four in cl for pt in four) != [(i, x) for i in range(m) for x in range(12)]:
            raise Bad("a class on clusters of twelve is not a partition")
    if special_order == "member_then_group":
        specials = [g_ + u * h for h in range(10) for g_ in range(S + 1, S + s)]
    else:
        specials = [g_ + u * h for g_ in range(S + 1, S + s) for h in range(10)]
    big = []
    for cl in small:
        for bb in range(5):
            big.append([[(i, 5 * x + (a + j * bb) % 5) for j, (i, x) in enumerate(four)]
                        for four in cl for a in range(5)])
    if len(big) != len(specials):
        raise Bad("number of classes and special points differ")
    for cl, sp in zip(big, specials):
        for four in cl:
            blk = [(6 * i + y % 6) + u * (y // 6) for i, y in four] + [sp]
            blocks.append(tuple(sorted(blk)))
    return blocks


# --------------------------------------------------------------------- driver

FILES = [(10, 7, "blocks10-7.txt"), (10, 27, "blocks10-27.txt"), (50, 27, "blocks50-27.txt"),
         (10, 39, "blocks10-39.txt"), (10, 47, "blocks10-47.txt")]


def main():
    if len(sys.argv) == 4:
        g, u = int(sys.argv[1]), int(sys.argv[2])
        print(check_design(read_blocks(sys.argv[3]), g, u, lambda x: x % u))
        return 0
    ok = True
    data = {}
    for g, u, name in FILES:
        path = os.path.join(HERE, name)
        try:
            B = read_blocks(path)
            if any(list(b) != sorted(b) for b in B):
                raise Bad("a line is not in increasing order")
            rep = check_design(B, g, u, lambda x, u=u: x % u)
            dmg = run_damage(B, g, u)
            data[(g, u)] = B
            print("PASS file %-16s %s; %d damaged copies rejected" % (name, rep, len(dmg)))
            for nm, why in dmg:
                print("       rejected: %s -> %s" % (nm, why))
        except Bad as e:
            ok = False
            print("FAIL file %s: %s" % (name, e))
    # recipes
    try:
        r27, base = recipe_27()
        print("27: difference tally (layer0, layer1, mixed) =", difference_tally_27(base))
        print("27: recipe alone   ", check_design(r27, 10, 27, lambda x: x % 27))
        if sorted(r27) != sorted(data[(10, 27)]):
            raise Bad("recipe for 10^27 does not give the file")
        print("27: recipe equals blocks10-27.txt as a multiset of blocks")
        r50 = inflate5(r27, 270)
        print("50^27: own inflation", check_design(r50, 50, 27, lambda x: x % 27))
        if sorted(r50) != sorted(data[(50, 27)]):
            raise Bad("own inflation does not give the file")
        print("50^27: own inflationequals blocks50-27.txt as a multiset of blocks")
        print("50^27: replacement rule holds for the file; blocks with 25 lifts:",
              check_inflation_rule(data[(10, 27)], data[(50, 27)], 270))
    except (Bad, KeyError) as e:
        ok = False
        print("FAIL 27 recipes:", repr(e))
    try:
        r7 = recipe_7()
        print("7: recipe alone    ", check_design(r7, 10, 7, lambda x: x % 7))
        if sorted(r7) != sorted(data[(10, 7)]):
            raise Bad("recipe for 10^7 does not give the file")
        print("7: recipe equals blocks10-7.txt as a multiset of blocks")
        f9 = fill9()
        print("fill 10^9          ", check_design(f9, 10, 9, lambda x: x % 9))
        f11 = fill11()
        print("fill 10^11 (Ling)  ", check_design(f11, 10, 11, lambda x: x % 11))
        print("39: anatomy", structure_big(data[(10, 39)], 5, 9, r7, f9))
        print("47: anatomy", structure_big(data[(10, 47)], 6, 11, r7, f11))
        for (m, s, fill) in ((5, 9, f9), (6, 11, f11)):
            u = 6 * m + s
            rb = recipe_big(m, s, r7, fill)
            print("%d: recipe alone   " % u, check_design(rb, 10, u, lambda x, u=u: x % u))
            if sorted(rb) != sorted(data[(10, u)]):
                raise Bad("recipe for 10^%d does not give the file" % u)
            print("%d: recipe equals blocks10-%d.txt as a multiset of blocks" % (u, u))
    except (Bad, KeyError) as e:
        ok = False
        print("FAIL 7/39/47 recipes:", repr(e))
    print("ALL PASS" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
