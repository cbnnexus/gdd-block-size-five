#!/usr/bin/env python3
"""Independent checker for an index-one 5-GDD of type g^15 (default g = 74).

Written from the definition only, before reading any program of the finder.

Definition checked. Points are 0 .. 15g-1. The team (group) of point p is p mod 15, so there
are fifteen teams of g points. A schedule is a list of blocks; it is a 5-GDD of type g^15 with
index one when
  (a) every block has exactly five different points, all in range, from five different teams;
  (b) every pair of points from different teams lies in exactly one block;
  (c) no pair of points from the same team lies in any block.
Consequences that are checked as well, each on its own: 21 g^2 / 2 blocks, all distinct;
7g/2 blocks through every point; 105 g^2 cross-team pairs; 15 g (g-1) / 2 teammate pairs;
C(15g, 2) pairs in all.

Every pair is looked up in an explicit (15g) x (15g) table of counts. No symmetry, no
automorphism and no sampling is used anywhere.

File format accepted (strict): ASCII; one block per line; five decimal numbers without sign or
leading zero, separated by one space; numbers increasing inside a line; lines in increasing
numerical (lexicographic on the five numbers) order; every line ended by LF; nothing else.

Usage:
  python -I audit74.py FILE [--g 74] [--sha256 HEX]     check a file
  python -I audit74.py FILE [--g 74] --selftest         also damage it in many ways and require
                                                        each damaged copy to be rejected
"""
import hashlib
import random
import sys

TEAMS = 15
K = 5


def parse_strict(data):
    """Return (blocks, None) or (None, reason). Strict byte-level format check."""
    if not isinstance(data, (bytes, bytearray)):
        return None, "input is not bytes"
    if len(data) == 0:
        return None, "empty file"
    if data[-1:] != b"\n":
        return None, "file does not end with LF"
    allowed = set(b"0123456789 \n")
    for i, ch in enumerate(data):
        if ch not in allowed:
            return None, "illegal byte 0x%02x at offset %d" % (ch, i)
    lines = bytes(data[:-1]).split(b"\n")
    blocks = []
    prev = None
    for ln, line in enumerate(lines, 1):
        toks = line.split(b" ")
        if len(toks) != K:
            return None, "line %d: %d fields instead of %d" % (ln, len(toks), K)
        blk = []
        for t in toks:
            if len(t) == 0:
                return None, "line %d: empty field (double or stray space)" % ln
            if len(t) > 1 and t[0:1] == b"0":
                return None, "line %d: leading zero" % ln
            if len(t) > 9:
                return None, "line %d: number too long" % ln
            blk.append(int(t))
        for a, b in zip(blk, blk[1:]):
            if not a < b:
                return None, "line %d: numbers not strictly increasing" % ln
        tb = tuple(blk)
        if prev is not None and not prev < tb:
            return None, "line %d: lines not in strictly increasing order" % ln
        prev = tb
        blocks.append(tb)
    return blocks, None


def check_design(blocks, g):
    """Definition-level check of a list of blocks. Returns (ok, reason, stats)."""
    stats = {}
    if g <= 0 or g % 2 != 0:
        return False, "g must be a positive even number", stats
    n = TEAMS * g
    want_blocks = 21 * g * g // 2
    want_degree = 7 * g // 2
    want_cross = 105 * g * g
    want_same = TEAMS * g * (g - 1) // 2
    want_pairs = n * (n - 1) // 2
    if want_cross + want_same != want_pairs:
        return False, "internal: pair totals disagree", stats
    if len(blocks) != want_blocks:
        return False, "block count %d, expected %d" % (len(blocks), want_blocks), stats

    seen = set()
    degree = [0] * n
    table = [bytearray(n) for _ in range(n)]      # table[a][b], a < b: number of blocks on {a,b}
    for idx, blk in enumerate(blocks):
        if len(blk) != K:
            return False, "block %d has %d points" % (idx, len(blk)), stats
        for p in blk:
            if type(p) is not int or p < 0 or p >= n:
                return False, "block %d: point %r out of range" % (idx, p), stats
        if len(set(blk)) != K:
            return False, "block %d repeats a point" % idx, stats
        if len({p % TEAMS for p in blk}) != K:
            return False, "block %d has two points of one team" % idx, stats
        key = frozenset(blk)
        if key in seen:
            return False, "block %d is a repeat of an earlier block" % idx, stats
        seen.add(key)
        s = sorted(blk)
        for p in s:
            degree[p] += 1
        for i in range(K):
            row = table[s[i]]
            for j in range(i + 1, K):
                q = s[j]
                if row[q] >= 2:
                    return False, "pair (%d,%d) in three or more blocks" % (s[i], q), stats
                row[q] += 1

    for p in range(n):
        if degree[p] != want_degree:
            return False, "point %d lies in %d blocks, expected %d" % (p, degree[p], want_degree), stats

    cross_once = same_absent = pairs = 0
    for a in range(n):
        row = table[a]
        ta = a % TEAMS
        for b in range(a + 1, n):
            pairs += 1
            c = row[b]
            if b % TEAMS == ta:
                if c != 0:
                    return False, "teammates %d and %d meet %d time(s)" % (a, b, c), stats
                same_absent += 1
            else:
                if c != 1:
                    return False, "cross-team pair (%d,%d) covered %d time(s)" % (a, b, c), stats
                cross_once += 1
    stats.update(points=n, blocks=len(blocks), degree=want_degree, pairs=pairs,
                 cross_once=cross_once, same_absent=same_absent)
    if pairs != want_pairs:
        return False, "pairs visited %d, expected %d" % (pairs, want_pairs), stats
    if cross_once != want_cross:
        return False, "cross pairs %d, expected %d" % (cross_once, want_cross), stats
    if same_absent != want_same:
        return False, "teammate pairs %d, expected %d" % (same_absent, want_same), stats
    return True, "ok", stats


def audit_bytes(data, g):
    blocks, why = parse_strict(data)
    if blocks is None:
        return False, "format: " + why, {}
    return check_design(blocks, g)


def serialise(blocks):
    rows = sorted(tuple(sorted(b)) for b in blocks)
    return ("".join(" ".join(map(str, r)) + "\n" for r in rows)).encode("ascii")


def selftest(data, g, seed=74015):
    """Damage the good file in many ways; every damaged copy must be rejected."""
    rng = random.Random(seed)
    good, why = parse_strict(data)
    assert good is not None, why
    n = TEAMS * g
    results = []

    def expect_reject(name, payload, as_blocks=False):
        if as_blocks:
            ok, reason, _ = check_design(payload, g)
        else:
            ok, reason, _ = audit_bytes(payload, g)
        results.append((name, (not ok), reason))

    # ---- malformed files (byte level) ----
    expect_reject("empty file", b"")
    expect_reject("no final LF", data[:-1])
    expect_reject("CRLF line ends", data.replace(b"\n", b"\r\n"))
    expect_reject("one CR inserted", data[:100] + b"\r" + data[100:])
    expect_reject("tab separator", data.replace(b" ", b"\t", 1))
    expect_reject("double space", data.replace(b" ", b"  ", 1))
    expect_reject("leading space", b" " + data)
    expect_reject("blank line at end", data + b"\n")
    expect_reject("blank line inside", data[:data.index(b"\n") + 1] + b"\n" + data[data.index(b"\n") + 1:])
    expect_reject("letter in file", data[:50] + b"x" + data[51:])
    expect_reject("minus sign", b"-" + data)
    expect_reject("leading zero", b"0" + data if data[0:1] != b"0" else b"00" + data[1:])
    first_nl = data.index(b"\n")
    expect_reject("six numbers on a line", data[:first_nl] + b" 1109" + data[first_nl:])
    expect_reject("four numbers on a line", data[:data.rindex(b" ", 0, first_nl)] + data[first_nl:])
    expect_reject("NUL byte", data[:10] + b"\x00" + data[11:])
    expect_reject("non-ASCII digit", data + "١ 2 3 4 5\n".encode("utf-8"))
    second_nl = data.index(b"\n", first_nl + 1)
    expect_reject("two lines swapped (order)",
                  data[first_nl + 1:second_nl + 1] + data[:first_nl + 1] + data[second_nl + 1:])
    b0 = list(good[0])
    rev = (" ".join(map(str, [b0[1], b0[0]] + b0[2:])) + "\n").encode()
    expect_reject("numbers out of order in a line", rev + data[first_nl + 1:])

    # ---- incomplete or padded lists ----
    expect_reject("first block removed", serialise(good[1:]))
    expect_reject("last block removed", serialise(good[:-1]))
    expect_reject("random block removed", serialise(good[:777] + good[778:]))
    expect_reject("truncated to half", serialise(good[:len(good) // 2]))
    expect_reject("truncated mid-line", data[:len(data) // 2])
    expect_reject("one block duplicated (extra line)", good + [good[5]], as_blocks=True)
    expect_reject("one block replaced by a copy of another", good[:9] + [good[10]] + good[10:], as_blocks=True)
    expect_reject("same block, points permuted, added again", good[:9] + [tuple(reversed(good[10]))] + good[10:], as_blocks=True)
    expect_reject("point out of range", serialise(good[:-1] + [good[-1][:4] + (n,)]))
    expect_reject("block with a repeated point", good[:3] + [good[3][:4] + (good[3][0],)] + good[4:], as_blocks=True)
    expect_reject("block of four", good[:3] + [good[3][:4]] + good[4:], as_blocks=True)
    expect_reject("block of six", good[:3] + [good[3] + (good[4][0],)] + good[4:], as_blocks=True)
    ok, reason, _ = audit_bytes(data, g + 2)
    results.append(("checked against g+2", not ok, reason))
    ok, reason, _ = audit_bytes(data, g - 2)
    results.append(("checked against g-2", not ok, reason))

    # ---- one point replaced ----
    for t in range(4):
        i = rng.randrange(len(good))
        blk = list(good[i])
        j = rng.randrange(K)
        old = blk[j]
        if t % 2 == 0:      # replace by a teammate of the old point: keeps teams distinct
            new = (old + TEAMS * rng.randrange(1, g)) % n
            name = "one point replaced by a teammate"
        else:               # replace by a point of another team already present: two teammates meet
            other = blk[(j + 1) % K]
            new = (other + TEAMS * rng.randrange(1, g)) % n
            name = "one point replaced, two teammates in a block"
        blk[j] = new
        expect_reject(name, serialise(good[:i] + [tuple(blk)] + good[i + 1:]))

    # ---- trades that keep every count (blocks, block size, degrees, team pattern) ----
    by_point = {}
    for i, blk in enumerate(good):
        for p in blk:
            by_point.setdefault(p, []).append(i)

    def swap(i1, x, i2, y):
        b1 = tuple(sorted(y if p == x else p for p in good[i1]))
        b2 = tuple(sorted(x if p == y else p for p in good[i2]))
        out = list(good)
        out[i1], out[i2] = b1, b2
        return out, b1, b2

    done = 0
    while done < 15:        # teammate trades: x and y are teammates, exchange them between two blocks
        x = rng.randrange(n)
        y = (x + TEAMS * rng.randrange(1, g)) % n
        i1 = rng.choice(by_point[x])
        i2 = rng.choice(by_point[y])
        out, b1, b2 = swap(i1, x, i2, y)
        assert len({p % TEAMS for p in b1}) == K and len({p % TEAMS for p in b2}) == K
        deg = [0] * n
        for blk in out:
            for p in blk:
                deg[p] += 1
        assert len(out) == len(good) and all(d == 7 * g // 2 for d in deg)
        expect_reject("teammate trade (all counts kept)", serialise(out))
        done += 1
    done = 0
    while done < 15:        # cross-team trades that still leave five different teams in both blocks
        i1 = rng.randrange(len(good))
        i2 = rng.randrange(len(good))
        if i1 == i2:
            continue
        x = rng.choice(good[i1])
        y = rng.choice(good[i2])
        if x % TEAMS == y % TEAMS or x in good[i2] or y in good[i1]:
            continue
        out, b1, b2 = swap(i1, x, i2, y)
        if len({p % TEAMS for p in b1}) != K or len({p % TEAMS for p in b2}) != K:
            continue
        expect_reject("cross-team trade (all counts kept)", serialise(out))
        done += 1
    # whole-team relabelling that breaks the team structure: exchange two points of different teams everywhere
    x, y = 0, 1
    out = [tuple(sorted((y if p == x else x if p == y else p) for p in blk)) for blk in good]
    expect_reject("two points of different teams exchanged everywhere", serialise(out))
    # shift every label by one: team structure is kept (p mod 15 rotates), so this must be ACCEPTED
    out = [tuple(sorted((p + TEAMS) % n for p in blk)) for blk in good]
    ok, reason, _ = audit_bytes(serialise(out), g)
    results.append(("POSITIVE CONTROL: every label +15 (must be accepted)", ok, reason))
    perm = list(range(n))
    rng.shuffle(perm)
    # random relabelling inside teams and of teams: keeps the design, must be ACCEPTED
    tperm = list(range(TEAMS))
    rng.shuffle(tperm)
    inner = [rng.sample(range(g), g) for _ in range(TEAMS)]
    relabel = [0] * n
    for p in range(n):
        t, r = p % TEAMS, p // TEAMS
        relabel[p] = inner[t][r] * TEAMS + tperm[t]
    out = [tuple(sorted(relabel[p] for p in blk)) for blk in good]
    ok, reason, _ = audit_bytes(serialise(out), g)
    results.append(("POSITIVE CONTROL: random relabelling that respects teams (must be accepted)", ok, reason))
    # random relabelling that ignores teams: must be rejected
    out = [tuple(sorted(perm[p] for p in blk)) for blk in good]
    expect_reject("random relabelling that ignores teams", serialise(out))

    results = [r for r in results if r is not None]
    bad = [r for r in results if not r[1]]
    return results, bad


def main(argv):
    args = list(argv[1:])
    g = 74
    want_sha = None
    do_self = False
    path = None
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--g":
            g = int(args[i + 1]); i += 2
        elif a == "--sha256":
            want_sha = args[i + 1].lower(); i += 2
        elif a == "--selftest":
            do_self = True; i += 1
        else:
            path = a; i += 1
    if path is None:
        print(__doc__)
        return 2
    with open(path, "rb") as fh:
        data = fh.read()
    sha = hashlib.sha256(data).hexdigest()
    print("file      :", path)
    print("bytes     :", len(data))
    print("sha256    :", sha)
    if want_sha is not None and sha != want_sha:
        print("FAIL: SHA-256 differs from the expected", want_sha)
        return 1
    ok, reason, stats = audit_bytes(data, g)
    for k in ("points", "blocks", "degree", "pairs", "cross_once", "same_absent"):
        if k in stats:
            print("%-10s: %d" % (k, stats[k]))
    if not ok:
        print("FAIL:", reason)
        return 1
    print("PASS: 5-GDD of type %d^15, index one; every one of the %d pairs checked directly" % (g, stats["pairs"]))
    if do_self:
        results, bad = selftest(data, g)
        neg = [r for r in results if not r[0].startswith("POSITIVE")]
        pos = [r for r in results if r[0].startswith("POSITIVE")]
        for name, good_outcome, why in results:
            print("  %-7s %s  [%s]" % ("ok" if good_outcome else "WRONG", name, why))
        print("damaged copies rejected: %d of %d; valid relabellings accepted: %d of %d" % (
            sum(1 for r in neg if r[1]), len(neg), sum(1 for r in pos if r[1]), len(pos)))
        if bad:
            print("SELFTEST FAIL")
            return 1
        print("SELFTEST PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
