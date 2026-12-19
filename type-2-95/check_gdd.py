#!/usr/bin/env python3
"""Independent checker for a 5-GDD of type 2^n.

Written from the definition only; it shares no code with the generate, test
and verify programs of the designs it is used on.

Definition checked.  Points are the integers 0 .. 2n-1.  The groups are the
n pairs {i, i+n}, 0 <= i < n.  A 5-GDD of type 2^n (index one) is a list of
5-element subsets (blocks) of the point set such that
  * every pair of distinct points from different groups lies in exactly one
    block, and
  * no pair of points from the same group lies in any block.

Usage:
    python check_gdd.py <n> <file>          check one schedule file
    python check_gdd.py --selftest <n> <file>
        additionally damage the (valid) schedule in many ways and require
        that each damaged copy is rejected.

The file format is strict: one block per line, exactly five decimal integers
separated by single spaces, no signs, no leading zeros, no blank lines.

No symmetry and no arithmetic structure of the construction is assumed: the
checker counts, for all C(2n,2) unordered pairs, the number of blocks
containing the pair, by brute force over the ten pairs in each block, and
then compares against the required count pair by pair.
"""
import re
import sys
from itertools import combinations

TOKEN = re.compile(r"(0|[1-9][0-9]*)\Z")


def parse(text):
    """Strict parser.  Returns (blocks, errors)."""
    errors = []
    blocks = []
    if text == "":
        return blocks, ["empty file"]
    if not text.endswith("\n"):
        errors.append("file does not end with a newline")
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    for ln, line in enumerate(lines, 1):
        parts = line.split(" ")
        if len(parts) != 5:
            errors.append("line %d: expected 5 fields, found %d" % (ln, len(parts)))
            continue
        ok = True
        vals = []
        for p in parts:
            if not TOKEN.match(p):
                errors.append("line %d: bad token %r" % (ln, p))
                ok = False
                break
            vals.append(int(p))
        if ok:
            blocks.append((ln, vals))
    return blocks, errors


def check(n, blocks, max_report=10):
    """Check the definition.  blocks is a list of (line number, [5 ints]).

    Returns (errors, stats)."""
    v = 2 * n
    errors = []

    def err(msg):
        if len(errors) < max_report:
            errors.append(msg)
        elif len(errors) == max_report:
            errors.append("... further errors suppressed")

    # Necessary counts, derived here from the definition.
    cross_pairs = v * (v - 2) // 2            # pairs in different groups
    if (v * (v - 2)) % 20 != 0 or (v - 2) % 4 != 0:
        err("n=%d fails the divisibility conditions" % n)
    want_blocks = cross_pairs // 10
    want_rep = (v - 2) // 4

    if len(blocks) != want_blocks:
        err("block count %d, expected %d" % (len(blocks), want_blocks))

    count = [[0] * v for _ in range(v)]       # count[a][b], a < b
    rep = [0] * v
    seen = {}
    for ln, vals in blocks:
        bad = False
        for x in vals:
            if not (0 <= x < v):
                err("line %d: label %d out of range 0..%d" % (ln, x, v - 1))
                bad = True
        if len(set(vals)) != 5:
            err("line %d: repeated point in block %r" % (ln, vals))
            bad = True
        if bad:
            continue
        key = frozenset(vals)
        if key in seen:
            err("line %d: same block as line %d" % (ln, seen[key]))
        else:
            seen[key] = ln
        for x in vals:
            rep[x] += 1
        for a, b in combinations(sorted(vals), 2):
            count[a][b] += 1

    once = absent_partner = 0
    for a in range(v):
        for b in range(a + 1, v):
            c = count[a][b]
            same_group = (b - a == n)          # groups are {i, i+n}
            if same_group:
                if c != 0:
                    err("partners %d,%d meet %d times" % (a, b, c))
                else:
                    absent_partner += 1
            else:
                if c != 1:
                    err("pair %d,%d covered %d times" % (a, b, c))
                else:
                    once += 1
    for x in range(v):
        if rep[x] != want_rep:
            err("point %d lies in %d blocks, expected %d" % (x, rep[x], want_rep))

    if once != cross_pairs:
        err("only %d of %d cross pairs covered exactly once" % (once, cross_pairs))
    if absent_partner != n:
        err("only %d of %d partner pairs absent" % (absent_partner, n))
    stats = dict(points=v, blocks=len(blocks), want_blocks=want_blocks,
                 per_point=want_rep, cross_pairs_once=once,
                 cross_pairs=cross_pairs, partners_absent=absent_partner,
                 distinct_blocks=len(seen))
    return errors, stats


def check_text(n, text):
    blocks, perr = parse(text)
    errors, stats = check(n, blocks)
    return perr + errors, stats


def selftest(n, text):
    """Damage a valid schedule and insist every damaged copy is rejected."""
    import random
    rng = random.Random(20261219 + n)
    v = 2 * n
    lines = text.split("\n")[:-1]
    rows = [list(map(int, l.split(" "))) for l in lines]
    m = len(rows)

    def render(rs):
        return "".join(" ".join(map(str, r)) + "\n" for r in rs)

    damaged = []

    def add(name, t):
        damaged.append((name, t))

    # 1. change one label to another in-range label (every block index sampled)
    for _ in range(150):
        rs = [r[:] for r in rows]
        i = rng.randrange(m); j = rng.randrange(5)
        new = rng.randrange(v)
        while new == rs[i][j]:
            new = rng.randrange(v)
        rs[i][j] = new
        add("change label", render(rs))
    # 2. swap two points lying in two different blocks
    for _ in range(100):
        rs = [r[:] for r in rows]
        i, k = rng.sample(range(m), 2)
        a, b = rng.randrange(5), rng.randrange(5)
        if rs[i][a] == rs[k][b]:
            continue
        rs[i][a], rs[k][b] = rs[k][b], rs[i][a]
        add("swap between blocks", render(rs))
    # 3. delete a block / duplicate a block / replace a block by a duplicate
    for _ in range(30):
        i = rng.randrange(m)
        add("delete block", render(rows[:i] + rows[i + 1:]))
        add("duplicate block", render(rows + [rows[i]]))
        k = rng.randrange(m)
        if k != i:
            rs = [r[:] for r in rows]; rs[k] = rows[i][:]
            add("replace by duplicate", render(rs))
    # 4. replace a point by its partner (keeps the replication numbers plausible)
    for _ in range(60):
        rs = [r[:] for r in rows]
        i = rng.randrange(m); j = rng.randrange(5)
        rs[i][j] = (rs[i][j] + n) % v
        add("point -> partner", render(rs))
    # 5. apply a transposition of two labels to ONE half of the file only
    for _ in range(40):
        a, b = rng.sample(range(v), 2)
        rs = [r[:] for r in rows]
        for r in rs[: m // 2]:
            for j in range(5):
                if r[j] == a: r[j] = b
                elif r[j] == b: r[j] = a
        add("half transposition", render(rs))
    # 6. relabel globally by a transposition that is not partner-compatible
    for _ in range(40):
        a, b = rng.sample(range(v), 2)
        if (a - b) % n == 0:
            continue
        rs = [[b if x == a else a if x == b else x for x in r] for r in rows]
        add("global non-partner transposition", render(rs))
    # 7. out-of-range and format damage
    rs = [r[:] for r in rows]; rs[0][0] = v
    add("label 2n", render(rs))
    rs = [r[:] for r in rows]; rs[m - 1][4] = v + 7
    add("label too large", render(rs))
    add("negative label", text.replace(lines[3], "-" + lines[3], 1))
    add("six fields", text.replace(lines[5], lines[5] + " 0", 1))
    add("four fields", render(rows[:7] + [rows[7][:4]] + rows[8:]))
    add("no final newline", text[:-1])
    add("blank line", text + "\n")
    add("double space", text.replace(" ", "  ", 1))
    add("leading zero", text.replace(lines[2], "0" + lines[2], 1))
    add("tab separator", text.replace(" ", "\t", 1))
    add("trailing space", text.replace("\n", " \n", 1))
    add("CRLF", text.replace("\n", "\r\n", 1))
    add("empty", "")
    add("repeated point", render([[rows[0][0]] + rows[0][:4]] + rows[1:]))
    add("truncated", render(rows[: m - 5]))
    # Controls that must still PASS, to show the checker does not over-reject:
    # the cyclic shift x -> x+1 (mod 2n) maps partner pairs to partner pairs,
    # and the order of blocks and of points inside a block does not matter.
    rs = [[(x + 1) % v for x in r] for r in rows]
    t = render(rs)
    controls = [("cyclic shift by one (must pass)", t),
                ("blocks reversed and points permuted (must pass)",
                 render([r[::-1] for r in rows[::-1]]))]

    rejected = 0
    for name, t in damaged:
        errs, _ = check_text(n, t)
        if not errs:
            print("SELFTEST FAILURE: damaged copy accepted:", name)
            return False
        rejected += 1
    for name, t in controls:
        errs, _ = check_text(n, t)
        if errs:
            print("SELFTEST FAILURE: valid control rejected:", name, errs[:2])
            return False
    print("selftest: %d damaged copies rejected, %d valid controls accepted"
          % (rejected, len(controls)))
    return True


def main(argv):
    st = False
    if argv and argv[0] == "--selftest":
        st = True
        argv = argv[1:]
    if len(argv) != 2:
        print(__doc__)
        return 2
    n = int(argv[0])
    with open(argv[1], "rb") as f:
        raw = f.read()
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        print("FAIL: file is not ASCII")
        return 1
    errors, stats = check_text(n, text)
    print("n=%d  %s" % (n, argv[1]))
    for k in ("points", "blocks", "want_blocks", "distinct_blocks", "per_point",
              "cross_pairs_once", "cross_pairs", "partners_absent"):
        print("  %-18s %d" % (k, stats[k]))
    if errors:
        print("FAIL")
        for e in errors:
            print("  " + e)
        return 1
    print("PASS: 5-GDD of type 2^%d (every cross pair once, no partner pair)" % n)
    if st and not selftest(n, text):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
