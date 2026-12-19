#!/usr/bin/env python3
"""Independent audit of a claimed group divisible design with block size five,
index one and type g^15 (written for g = 26, type 26^15).

Written from the definition only, without reading the finder's generator or
checker.  Standard library only.  Usage, from the folder holding the files:

    python -I audit26.py                      (gdd_26_15.json, blocks_26_15.txt)
    python -I audit26.py RECIPE.json LIST.txt [EXPECTED_SHA256]

Definition checked.  A 5-GDD of type g^15 and index one is a set V of 15g
points, a partition of V into 15 groups of g points, and a family of blocks,
each a set of five points of V, such that two points of the same group lie
together in no block and two points of different groups lie together in
exactly one block.

What is done:
 1. The recipe is expanded by this file's own code (base block + 2j mod N).
 2. The supplied text list is parsed strictly, hashed, and compared with the
    expansion as a set of blocks.
 3. `audit` is run on the parsed list and on the expansion.  It counts every
    one of the C(15g,2) unordered pairs of points from an explicit table and
    uses no symmetry, no orbit and no arithmetic structure of the design.  A
    second, differently organised pass (`audit_by_neighbours`) checks, point
    by point, that the points met are exactly the points outside its group.
 4. Negative tests: damaged lists and damaged recipes must all be rejected,
    and a randomly relabelled copy (same design, no cyclic structure left)
    must be accepted.
 5. Separately, and only as a cross-check of the recipe, the 728 difference
    classes of Z_N under x -> x+2 are counted.
"""
import hashlib
import json
import random
import sys
from itertools import combinations

U = 15  # number of groups
K = 5   # block size


# --------------------------------------------------------------------------
# the exact check, from the definition
# --------------------------------------------------------------------------
def audit(blocks, group_of, v, g):
    """Return (problems, facts).  `blocks` is any sequence of blocks (each a
    sequence of points), `group_of` a list giving the group label of every
    point 0..v-1.  problems == [] means: valid 5-GDD of type g^15, index 1."""
    problems = []
    facts = {}
    if v != U * g:
        problems.append("v is not 15g")
    # groups: a partition of the v points into 15 classes of g points
    if len(group_of) != v:
        return ["group table does not cover the point set"], facts
    sizes = {}
    for x in range(v):
        sizes[group_of[x]] = sizes.get(group_of[x], 0) + 1
    if len(sizes) != U or any(s != g for s in sizes.values()):
        problems.append("groups are not 15 classes of g points: %r" % sorted(sizes.values()))
    # blocks: well formed
    good = []
    for n, b in enumerate(blocks):
        if not isinstance(b, (list, tuple)) or len(b) != K:
            problems.append("block %d does not have five entries" % n)
            continue
        if any(type(x) is not int for x in b):
            problems.append("block %d has a non-integer entry" % n)
            continue
        if any(x < 0 or x >= v for x in b):
            problems.append("block %d has a point outside 0..v-1" % n)
            continue
        if len(set(b)) != K:
            problems.append("block %d repeats a point" % n)
            continue
        good.append(tuple(sorted(b)))
    if len(problems) > 20:
        return problems[:20] + ["..."], facts
    want_blocks = 21 * g * g // 2          # = 105 g^2 / 10
    facts["blocks"] = len(good)
    if 21 * g * g % 2 or len(good) != want_blocks:
        problems.append("block count %d, expected %d" % (len(good), want_blocks))
    if len(set(good)) != len(good):
        problems.append("%d repeated blocks" % (len(good) - len(set(good))))
    not_transversal = sum(1 for b in good if len({group_of[x] for x in b}) != K)
    if not_transversal:
        problems.append("%d blocks meet a group twice" % not_transversal)
    # explicit table of all pairs; filled from the blocks, then read in full
    table = [bytearray(v) for _ in range(v)]
    degree = [0] * v
    overflow = False
    for b in good:
        for x in b:
            degree[x] += 1
        for x, y in combinations(b, 2):      # x < y because b is sorted
            if table[x][y] == 255:
                overflow = True
            else:
                table[x][y] += 1
    if overflow:
        problems.append("a pair occurs more than 255 times")
    want_degree = 7 * g // 2
    bad_degree = [x for x in range(v) if degree[x] != want_degree]
    facts["degree"] = sorted(set(degree))
    if 7 * g % 2 or bad_degree:
        problems.append("%d points not in exactly %d blocks" % (len(bad_degree), want_degree))
    examined = cross_once = cross_bad = same_absent = same_bad = 0
    for x in range(v):
        row = table[x]
        gx = group_of[x]
        for y in range(x + 1, v):
            examined += 1
            c = row[y]
            if group_of[y] == gx:
                if c == 0:
                    same_absent += 1
                else:
                    same_bad += 1
            elif c == 1:
                cross_once += 1
            else:
                cross_bad += 1
    facts.update(pairs_examined=examined, cross_once=cross_once, cross_bad=cross_bad,
                 same_absent=same_absent, same_bad=same_bad)
    if examined != v * (v - 1) // 2:
        problems.append("pair loop did not visit every pair")
    if cross_bad:
        problems.append("%d cross-group pairs not covered exactly once" % cross_bad)
    if same_bad:
        problems.append("%d same-group pairs covered" % same_bad)
    if cross_once != 105 * g * g:
        problems.append("cross pairs covered once: %d, expected %d" % (cross_once, 105 * g * g))
    if same_absent != U * g * (g - 1) // 2:
        problems.append("same-group pairs absent: %d, expected %d" % (same_absent, U * g * (g - 1) // 2))
    return problems, facts


def audit_by_neighbours(blocks, group_of, v, g):
    """Second pass, organised by point instead of by pair: the points met by x,
    listed with multiplicity, must be exactly the v-g points outside x's group."""
    met = [[] for _ in range(v)]
    for b in blocks:
        if len(b) != K:
            return ["block without five entries"]
        for x in b:
            if type(x) is not int or not 0 <= x < v:
                return ["bad point"]
            met[x].extend(y for y in b if y != x)
    problems = []
    for x in range(v):
        want = [y for y in range(v) if group_of[y] != group_of[x]]
        if sorted(met[x]) != want:
            problems.append("point %d does not meet each outside point exactly once" % x)
            if len(problems) > 5:
                break
    if len(set(tuple(sorted(b)) for b in blocks)) != 21 * g * g // 2:
        problems.append("wrong number of distinct blocks")
    return problems


# --------------------------------------------------------------------------
# reading the two supplied files
# --------------------------------------------------------------------------
def expand(recipe):
    """Base blocks under x -> x+2j mod N: full orbits j < N/2, short j < N/10."""
    n = recipe["N"]
    g = recipe["g"]
    if n != U * g or n % 10:
        raise ValueError("N must be 15g and divisible by 10")
    out = []
    for base, length in ((recipe["base_blocks"], n // 2), (recipe["short_blocks"], n // 10)):
        for blk in base:
            if len(blk) != K or any(type(x) is not int or not 0 <= x < n for x in blk):
                raise ValueError("bad base block %r" % (blk,))
            for j in range(length):
                out.append(tuple(sorted((x + 2 * j) % n for x in blk)))
    return out


def parse_list(data, v):
    """Strict reader: ASCII, LF line ends, final newline, five canonical decimal
    numbers per line separated by single spaces.  Returns the blocks as written."""
    if not data.endswith(b"\n") or b"\r" in data:
        raise ValueError("list must use LF line ends and end with a newline")
    blocks = []
    for n, line in enumerate(data[:-1].split(b"\n"), 1):
        parts = line.split(b" ")
        if len(parts) != K:
            raise ValueError("line %d does not have five fields" % n)
        blk = []
        for p in parts:
            if not p.isdigit() or str(int(p)).encode() != p:
                raise ValueError("line %d has a malformed number" % n)
            if int(p) >= v:
                raise ValueError("line %d has a point outside 0..v-1" % n)
            blk.append(int(p))
        blocks.append(tuple(blk))
    return blocks


def difference_check(recipe):
    """Cross-check of the recipe only (this one does use the cyclic structure).
    Pairs {x,y} in different groups fall into classes (y-x mod N, x mod 2) under
    x -> x+2; a full orbit covers each class of its 20 ordered pairs once, and a
    short block {x, x+N/5, ...} developed N/10 times covers its 4 classes once."""
    n = recipe["N"]
    seen = {}
    for blk in recipe["base_blocks"]:
        for x in blk:
            for y in blk:
                if x != y:
                    key = ((y - x) % n, x % 2)
                    seen[key] = seen.get(key, 0) + 1
    for blk in recipe["short_blocks"]:
        if sorted((x - blk[0]) % n for x in blk) != [i * n // 5 for i in range(5)]:
            return ["short block is not a coset of the subgroup of order 5"]
        for i in range(1, 5):
            key = (i * n // 5, blk[0] % 2)
            seen[key] = seen.get(key, 0) + 1
    want = {(d, p) for d in range(1, n) if d % U for p in (0, 1)}
    problems = []
    if set(seen) != want:
        problems.append("difference classes covered are not the %d required" % len(want))
    if any(c != 1 for c in seen.values()):
        problems.append("a difference class is covered more than once")
    return problems


# --------------------------------------------------------------------------
# negative tests
# --------------------------------------------------------------------------
def negative_tests(blocks, group_of, v, g, recipe, data, rng):
    """Every damaged input must be rejected; an isomorphic copy must pass.
    Returns (names of tests that behaved correctly, names that did not)."""
    ok, wrong = [], []

    def expect_reject(name, damaged, groups=group_of):
        p1, _ = audit(damaged, groups, v, g)
        p2 = audit_by_neighbours(damaged, groups, v, g)
        (ok if p1 and p2 else wrong).append(name)

    def with_block(i, new):
        d = list(blocks)
        d[i] = tuple(new)
        return d

    index_of = {b: i for i, b in enumerate(blocks)}
    b0 = blocks[0]

    expect_reject("one block removed", blocks[1:])
    expect_reject("one block added twice", blocks + [blocks[7]])
    expect_reject("one block replaced by a copy of another", with_block(3, blocks[11]))
    expect_reject("block with four points", with_block(5, blocks[5][:4]))
    expect_reject("block with six points", with_block(5, blocks[5] + (next(x for x in range(v) if x not in blocks[5]),)))
    expect_reject("point equal to v", with_block(9, blocks[9][:4] + (v,)))
    expect_reject("negative point", with_block(9, (-1,) + blocks[9][1:]))
    expect_reject("non-integer point", with_block(9, (float(blocks[9][0]),) + blocks[9][1:]))
    expect_reject("text in place of a point", with_block(9, (str(blocks[9][0]),) + blocks[9][1:]))
    expect_reject("repeated point in a block", with_block(2, (blocks[2][0],) + blocks[2][:4]))
    # a teammate of one member replaces another member (same-group pair appears)
    mate = next(x for x in range(v) if group_of[x] == group_of[b0[0]] and x not in b0)
    expect_reject("two teammates in one block", with_block(0, (b0[0], mate) + b0[2:]))
    # one block translated by 1: still five distinct groups, counts of blocks kept
    expect_reject("one block shifted by one", with_block(0, tuple(sorted((x + 1) % v for x in b0))))
    # empty list, and the design with a wrong group table
    expect_reject("empty list", [])
    expect_reject("groups by x mod 13", blocks, [x % 13 for x in range(v)])
    expect_reject("groups by x // g", blocks, [x // g for x in range(v)])
    expect_reject("groups by x mod 30", blocks, [x % 30 for x in range(v)])

    # count-preserving trades: swap two teammates between two blocks.  Number of
    # blocks, blocks per point and the groups met by each block all stay the same.
    trades = 0
    for _ in range(4000):
        if trades == 60:
            break
        i, j = rng.randrange(len(blocks)), rng.randrange(len(blocks))
        bi, bj = blocks[i], blocks[j]
        if i == j or set(bi) & set(bj):
            continue
        x = rng.choice(bi)
        ys = [y for y in bj if group_of[y] == group_of[x]]
        if not ys:
            continue
        y = ys[0]
        d = list(blocks)
        d[i] = tuple(sorted(set(bi) - {x} | {y}))
        d[j] = tuple(sorted(set(bj) - {y} | {x}))
        trades += 1
        p1, _ = audit(d, group_of, v, g)
        p2 = audit_by_neighbours(d, group_of, v, g)
        deg = [0] * v
        for b in d:
            for z in b:
                deg[z] += 1
        counts_kept = (len(d) == len(blocks) and len(set(deg)) == 1
                       and all(len({group_of[z] for z in b}) == K for b in d))
        if not (p1 and p2 and counts_kept):
            wrong.append("teammate trade %d" % trades)
    (ok if trades == 60 else wrong).append("60 count-preserving teammate trades rejected")

    # count-preserving trades across groups: swap x in one block with y in another
    # (different groups) keeping both blocks on five distinct groups.
    trades = 0
    for _ in range(40000):
        if trades == 60:
            break
        i, j = rng.randrange(len(blocks)), rng.randrange(len(blocks))
        bi, bj = blocks[i], blocks[j]
        if i == j or set(bi) & set(bj):
            continue
        x, y = rng.choice(bi), rng.choice(bj)
        ni = tuple(sorted(set(bi) - {x} | {y}))
        nj = tuple(sorted(set(bj) - {y} | {x}))
        if len({group_of[z] for z in ni}) != K or len({group_of[z] for z in nj}) != K:
            continue
        d = list(blocks)
        d[i], d[j] = ni, nj
        trades += 1
        p1, _ = audit(d, group_of, v, g)
        p2 = audit_by_neighbours(d, group_of, v, g)
        if not (p1 and p2):
            wrong.append("cross trade %d" % trades)
    (ok if trades == 60 else wrong).append("60 count-preserving cross-group trades rejected")

    # every single-point substitution in a sample of blocks
    subs = 0
    for _ in range(300):
        i = rng.randrange(len(blocks))
        pos = rng.randrange(K)
        new = rng.randrange(v)
        if new in blocks[i]:
            continue
        subs += 1
        d = with_block(i, tuple(sorted(blocks[i][:pos] + blocks[i][pos + 1:] + (new,))))
        p1, _ = audit(d, group_of, v, g)
        if not p1 or not audit_by_neighbours(d, group_of, v, g):
            wrong.append("substitution %d" % subs)
    ok.append("%d random single-point substitutions rejected" % subs)

    # positive control: a random relabelling is the same design with no cyclic
    # structure visible; it must pass (the audit must not depend on symmetry)
    perm = list(range(v))
    rng.shuffle(perm)
    moved = [tuple(perm[x] for x in b) for b in blocks]
    rng.shuffle(moved)
    moved_groups = [None] * v
    for x in range(v):
        moved_groups[perm[x]] = "team-%d" % group_of[x]
    p1, _ = audit(moved, moved_groups, v, g)
    p2 = audit_by_neighbours(moved, moved_groups, v, g)
    (ok if not p1 and not p2 else wrong).append("random relabelling accepted")
    # ... and the relabelled blocks against the original groups must fail
    expect_reject("relabelled blocks with the old groups", moved)

    # damaged recipes: change one number of one base block, in every position
    damaged_recipes = rejected = 0
    for i in range(len(recipe["base_blocks"])):
        for pos in range(K):
            r = json.loads(json.dumps(recipe))
            r["base_blocks"][i][pos] = (r["base_blocks"][i][pos] + 2) % v
            damaged_recipes += 1
            try:
                d = expand(r)
            except ValueError:
                rejected += 1
                continue
            if audit(d, group_of, v, g)[0] and difference_check(r):
                rejected += 1
    (ok if rejected == damaged_recipes else wrong).append(
        "%d of %d one-number changes to the recipe rejected" % (rejected, damaged_recipes))
    r = json.loads(json.dumps(recipe))
    r["short_blocks"] = r["short_blocks"][:1]
    (ok if audit(expand(r), group_of, v, g)[0] and difference_check(r) else wrong).append("recipe without a short block")
    r = json.loads(json.dumps(recipe))
    r["base_blocks"] = r["base_blocks"][:-1]
    (ok if audit(expand(r), group_of, v, g)[0] and difference_check(r) else wrong).append("recipe without a base block")

    # damaged text
    def expect_parse_error(name, damaged):
        try:
            parse_list(damaged, v)
        except ValueError:
            ok.append(name)
        else:
            wrong.append(name)

    expect_parse_error("text: CRLF line ends", data.replace(b"\n", b"\r\n"))
    expect_parse_error("text: no final newline", data[:-1])
    expect_parse_error("text: blank line", data + b"\n")
    expect_parse_error("text: double space", data.replace(b" ", b"  ", 1))
    expect_parse_error("text: leading zero", b"00" + data[1:] if data[:2] == b"0 " else b"0" + data)
    expect_parse_error("text: four numbers on a line", data[data.index(b" ") + 1:])
    expect_parse_error("text: letters", b"a b c d e\n" + data)
    expect_parse_error("text: point 390", data[:-1] + b"\n1 2 3 4 %d\n" % v)
    expect_parse_error("text: minus sign", b"-" + data)
    return ok, wrong


# --------------------------------------------------------------------------
def main(argv):
    recipe_path = argv[1] if len(argv) > 1 else "gdd_26_15.json"
    list_path = argv[2] if len(argv) > 2 else "blocks_26_15.txt"
    want_sha = argv[3] if len(argv) > 3 else (
        "984a40a8556be5152d31e1b284e9436ac57be398ed1addad50bf06bbc5e12bcc" if len(argv) < 2 else None)
    failures = []

    with open(recipe_path, "rb") as f:
        recipe = json.loads(f.read().decode("ascii"))
    g, v = recipe["g"], recipe["N"]
    group_of = [x % U for x in range(v)]          # the claim: groups are residues mod 15
    print("type %d^15: %d points, %d groups of %d" % (g, v, U, g))

    with open(list_path, "rb") as f:
        data = f.read()
    sha = hashlib.sha256(data).hexdigest()
    print("list file: %d bytes, SHA-256 %s" % (len(data), sha))
    if want_sha and sha != want_sha.lower():
        failures.append("SHA-256 differs from the claimed %s" % want_sha)

    listed = parse_list(data, v)
    if any(list(b) != sorted(b) for b in listed):
        failures.append("a listed block is not in increasing order")
    if listed != sorted(listed):
        failures.append("the list is not in sorted order")
    generated = expand(recipe)
    if sorted(generated) != listed:
        failures.append("the list is not the expansion of the recipe")
    canonical = "".join(" ".join(map(str, b)) + "\n" for b in sorted(generated)).encode("ascii")
    if canonical != data:
        failures.append("the list is not byte for byte the sorted expansion of the recipe")
    print("recipe: %d base blocks, %d short blocks -> %d blocks, %d distinct; equal to the list as sets: %s; bytes equal: %s"
          % (len(recipe["base_blocks"]), len(recipe["short_blocks"]), len(generated), len(set(generated)),
             sorted(generated) == listed, canonical == data))

    for name, blocks in (("supplied list", listed), ("own expansion of the recipe", generated)):
        problems, facts = audit(blocks, group_of, v, g)
        problems += audit_by_neighbours(blocks, group_of, v, g)
        print("%s: %s" % (name, json.dumps(facts, sort_keys=True)))
        if problems:
            failures.append("%s: %s" % (name, "; ".join(problems)))

    dc = difference_check(recipe)
    print("difference classes of the recipe (cross-check, uses symmetry): %s" % ("all 28g covered once" if not dc else dc))
    if dc:
        failures.append("difference check: " + "; ".join(dc))

    if not failures:
        ok, wrong = negative_tests(listed, group_of, v, g, recipe, data, random.Random(26015))
        print("negative tests behaving correctly: %d" % len(ok))
        for name in ok:
            print("  ok  " + name)
        for name in wrong:
            print("  WRONG  " + name)
        if wrong:
            failures.append("negative tests accepted damaged input: " + ", ".join(wrong))

    if failures:
        print("FAIL")
        for f in failures:
            print("  " + f)
        return 1
    print("PASS: a 5-GDD of type %d^15 with index one: %d blocks, %d per point, all %d cross-group pairs once, "
          "all %d same-group pairs absent, %d pairs examined"
          % (g, len(listed), 7 * g // 2, 105 * g * g, U * g * (g - 1) // 2, v * (v - 1) // 2))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
