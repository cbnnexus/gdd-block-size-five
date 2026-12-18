#!/usr/bin/env python3
"""Independent strict checker for a 5-GDD of type 3^65 (index 1).

Written by the checking session (Claude, a different model family from the
finder) from the definition only.
It does not import or reuse the finder's code.

Definition checked.  A 5-GDD of type 3^65 is a triple (X, G, B) where
  * X is a set of 195 points (here 0..194),
  * G partitions X into 65 groups of size 3,
  * B is a set of 5-subsets of X (blocks),
  * every pair of points from different groups lies in exactly one block,
  * every pair of points from the same group lies in no block.

Usage
  python verify_independent.py                 check blocks.txt, recipe.txt, PROOF.md tables
  python verify_independent.py --blocks FILE   check another block file
  python verify_independent.py --selftest      also run damage / malformed-input tests

Exit status 0 only if every check passes.

Three separate routes are used, sharing no code:
  A. the block file alone: strict parse, pair counting, and the groups are
     DERIVED from the blocks (the uncovered pairs must be 65 disjoint triangles),
     then compared with the claimed groups;
  B. my own expansion of the 13-row recipe under my own reading of the rule in
     PROOF.md, compared with the block file as a set of sets;
  C. the difference argument of PROOF.md, recomputed from the 13 rows, which
     proves the design without expanding any block.
"""
import hashlib
import itertools
import os
import re
import sys

V = 195          # points
NGROUPS = 65     # groups
GSIZE = 3        # group size
K = 5            # block size
NBLOCKS = 1872   # 195*192 / (5*4)
REPL = 48        # blocks per point: 192/4
HERE = os.path.dirname(os.path.abspath(__file__))

LINE_RE = re.compile(rb"^(0|[1-9][0-9]{0,2})( (0|[1-9][0-9]{0,2})){4}$")


class Reject(Exception):
    pass


# --------------------------------------------------------------------------
# Route A: the block file by itself
# --------------------------------------------------------------------------
def parse_blocks(data: bytes, expect=NBLOCKS):
    """Strict parser: exactly `expect` lines, LF or CRLF, each exactly five
    canonical decimal integers separated by single spaces, nothing else."""
    if not isinstance(data, (bytes, bytearray)):
        raise Reject("input must be bytes")
    if len(data) == 0:
        raise Reject("empty file")
    if b"\x00" in data:
        raise Reject("NUL byte")
    if not data.endswith(b"\n"):
        raise Reject("file does not end with a newline")
    body = data[:-1]
    lines = body.split(b"\n")
    crlf = [ln.endswith(b"\r") for ln in lines]
    if any(crlf) and not all(crlf):
        raise Reject("mixed line endings")
    if all(crlf):
        lines = [ln[:-1] for ln in lines]
    if len(lines) != expect:
        raise Reject(f"expected {expect} lines, found {len(lines)}")
    blocks = []
    for n, ln in enumerate(lines, 1):
        if not LINE_RE.match(ln):
            raise Reject(f"line {n}: malformed: {ln[:60]!r}")
        pts = [int(t) for t in ln.split(b" ")]
        if len(pts) != K:
            raise Reject(f"line {n}: not {K} entries")
        for p in pts:
            if not (0 <= p < V):
                raise Reject(f"line {n}: point {p} out of range")
        if len(set(pts)) != K:
            raise Reject(f"line {n}: repeated point in block")
        blocks.append(tuple(pts))
    return blocks


def claimed_group(x: int) -> int:
    """The partition claimed in PROOF.md: indices mod 32 inside each layer of
    96, and the last group {192,193,194}."""
    if x < 96:
        return x % 32
    if x < 192:
        return 32 + (x - 96) % 32
    return 64


def check_design(blocks, expect=NBLOCKS):
    """Check the definition.  Returns a dict of counts.  Raises Reject."""
    if len(blocks) != expect:
        raise Reject(f"expected {expect} blocks, found {len(blocks)}")
    as_sets = [frozenset(b) for b in blocks]
    for i, s in enumerate(as_sets, 1):
        if len(s) != K or len(blocks[i - 1]) != K:
            raise Reject(f"block {i}: not {K} distinct points")
        if not all(isinstance(p, int) and 0 <= p < V for p in s):
            raise Reject(f"block {i}: point out of range")
    if len(set(as_sets)) != len(as_sets):
        raise Reject("repeated block")

    # pair counts, full symmetric matrix
    cnt = [[0] * V for _ in range(V)]
    repl = [0] * V
    for s in as_sets:
        for p in s:
            repl[p] += 1
        for a, b in itertools.combinations(sorted(s), 2):
            cnt[a][b] += 1
            cnt[b][a] += 1
    bad = [p for p in range(V) if repl[p] != REPL]
    if bad:
        raise Reject(f"points not in exactly {REPL} blocks: {bad[:10]}")

    # the claimed partition really is 65 groups of 3
    members = {}
    for x in range(V):
        members.setdefault(claimed_group(x), []).append(x)
    if len(members) != NGROUPS or any(len(m) != GSIZE for m in members.values()):
        raise Reject("claimed partition is not 65 groups of 3")
    if sorted(p for m in members.values() for p in m) != list(range(V)):
        raise Reject("claimed partition does not cover the points")

    # every unordered pair, against the claimed partition
    total = cross_once = within_absent = 0
    missing = repeated = forbidden = 0
    for a in range(V):
        for b in range(a + 1, V):
            total += 1
            c = cnt[a][b]
            if claimed_group(a) == claimed_group(b):
                if c == 0:
                    within_absent += 1
                else:
                    forbidden += 1
            else:
                if c == 1:
                    cross_once += 1
                elif c == 0:
                    missing += 1
                else:
                    repeated += 1
    if total != V * (V - 1) // 2:
        raise Reject("pair enumeration wrong")
    if missing or repeated or forbidden:
        raise Reject(f"pairs: missing {missing}, repeated {repeated}, forbidden {forbidden}")
    if cross_once != 18720 or within_absent != 195 or total != 18915:
        raise Reject("pair totals wrong")

    # derive the groups from the blocks alone, without the claimed partition:
    # the uncovered pairs must form 65 vertex-disjoint triangles.
    if any(cnt[a][b] > 1 for a in range(V) for b in range(V) if a != b):
        raise Reject("a pair occurs more than once")
    derived = set()
    for a in range(V):
        un = [b for b in range(V) if b != a and cnt[a][b] == 0]
        if len(un) != GSIZE - 1:
            raise Reject(f"point {a} misses {len(un)} points, expected {GSIZE - 1}")
        if cnt[un[0]][un[1]] != 0:
            raise Reject(f"uncovered pairs at point {a} do not close a triangle")
        derived.add(frozenset([a] + un))
    if len(derived) != NGROUPS:
        raise Reject(f"derived {len(derived)} groups, expected {NGROUPS}")
    if derived != {frozenset(m) for m in members.values()}:
        raise Reject("derived groups differ from the claimed groups")

    return {"blocks": len(blocks), "pairs": total, "cross_once": cross_once,
            "within_absent": within_absent, "replication": REPL, "groups": len(derived)}


# --------------------------------------------------------------------------
# Route B: my own expansion of the recipe
# --------------------------------------------------------------------------
def parse_recipe(data: bytes):
    rows = parse_blocks(data, expect=13)
    return rows


def T(x: int) -> int:
    """Add one to the index inside each layer of 96, fix 192, swap 193/194."""
    if 0 <= x <= 95:
        return (x + 1) % 96
    if 96 <= x <= 191:
        return 96 + (x - 96 + 1) % 96
    return {192: 192, 193: 194, 194: 193}[x]


def S(x: int) -> int:
    """Exchange the two layers at every index; special points fixed."""
    if 0 <= x <= 95:
        return x + 96
    if 96 <= x <= 191:
        return x - 96
    return x


def expand(rows):
    out = []

    def orbit(start, n):
        cur = tuple(start)
        for _ in range(n):
            out.append(frozenset(cur))
            cur = tuple(T(p) for p in cur)
        return cur

    end = orbit(rows[0], 48)
    if frozenset(end) != frozenset(rows[0]):
        raise Reject("row 1 is not fixed by the 48th shift")
    for r in rows[1:13]:
        end = orbit(r, 96)
        if frozenset(end) != frozenset(r):
            raise Reject("T^96 does not return a row to itself")
    for r in rows[6:13]:
        if any(p >= 192 for p in r):
            raise Reject("swapped row contains a special point")
        orbit([S(p) for p in r], 96)
    return out


# --------------------------------------------------------------------------
# Route C: the difference proof, recomputed from the 13 rows
# --------------------------------------------------------------------------
def check_differences(rows):
    """Proof without expansion.  The group generated by T has order 96 and acts
    on ordinary points with two orbits (layers) of length 96.  Pair orbits:
      within layer L, circular distance d in 1..47: 96 pairs; d = 48: 48 pairs;
      d = 32 is the within-group class (must never occur);
      across layers, directed difference e = j - i mod 96 (A(i), B(j)): 96 pairs;
      special s with an ordinary point: see below.
    Each T-orbit of pairs must be hit by exactly one (base block, pair), with
    the short row counted correctly.  Returns the tables used by PROOF.md."""
    def layer(x):
        return x // 96

    def idx(x):
        return x % 96

    bases = [("r%d" % (i + 1), tuple(r), 96) for i, r in enumerate(rows[1:13], 1)]
    bases += [("r%dS" % (i + 1), tuple(S(p) for p in r), 96)
              for i, r in enumerate(rows[6:13], 6)]
    within = {0: {}, 1: {}}      # layer -> distance -> count
    cross = {}                   # directed difference -> count
    spec = {}                    # (special, layer, parity or None) -> count
    for name, r, n in bases:
        specials = [p for p in r if p >= 192]
        if len(specials) > 1:
            raise Reject(f"{name}: two special points")
        ords = [p for p in r if p < 192]
        for a, b in itertools.combinations(ords, 2):
            if layer(a) == layer(b):
                d = (idx(a) - idx(b)) % 96
                d = min(d, 96 - d)
                if d == 0:
                    raise Reject(f"{name}: repeated point")
                within[layer(a)][d] = within[layer(a)].get(d, 0) + 1
            else:
                if layer(a) == 1:
                    a, b = b, a
                e = (idx(b) - idx(a)) % 96
                cross[e] = cross.get(e, 0) + 1
        for s in specials:
            for a in ords:
                if s == 192:
                    key = (192, layer(a), None)
                else:
                    # T swaps 193 and 194, so the pair {193, L(i)} moves to
                    # {194, L(i+1)}: the orbit of {s, L(i)} is fixed by the
                    # parity of i together with s.  Normalise to "s = 193".
                    par = idx(a) % 2 if s == 193 else (idx(a) + 1) % 2
                    key = (193, layer(a), par)
                spec[key] = spec.get(key, 0) + 1

    # the short row: 0 48 | 96 144 | 192, stabiliser {T^0, T^48}
    r1 = rows[0]
    if sorted(r1) != [0, 48, 96, 144, 192]:
        raise Reject("row 1 is not the expected short starter")
    # its 48 shifts cover: within distance 48 in both layers (48 pairs each,
    # the full class), cross differences 0 and 48 (each class has 96 pairs:
    # A(i)B(i), A(i+48)B(i+48) over 48 shifts = all 96; likewise for 48), and
    # 192 with every ordinary point (2 per layer per shift, 48 shifts = 96).
    full_within = {d: 1 for d in range(1, 48) if d != 32}
    for L in (0, 1):
        if within[L] != full_within:
            raise Reject(f"layer {L}: within-layer distances are not 1..47 minus 32, each once")
    full_cross = {e: 1 for e in range(96) if e not in (0, 48)}
    if cross != full_cross:
        raise Reject("cross differences are not all of 1..95 minus 48, each once")
    # 193/194: orbit of {193, L(i)} has 96 pairs (i even with 193, i odd with 194).
    # Needed: each of (layer, parity) classes exactly once.
    need_spec = {(193, L, par): 1 for L in (0, 1) for par in (0, 1)}
    if spec != need_spec:
        raise Reject(f"special-point classes wrong: {spec}")
    # count: classes * sizes must give all 18,720 pairs
    n_pairs = (2 * 46 * 96 + 2 * 48        # within layers
               + 94 * 96 + 2 * 96           # across layers
               + 192                        # with 192
               + 4 * 96)                    # with 193/194
    if n_pairs != 18720:
        raise Reject("orbit count does not add up")
    return within, cross


def parse_tables(md: str):
    """Read the two printed tables in PROOF.md."""
    fences = re.findall(r"~~~text\n(.*?)~~~", md, flags=re.S)
    if len(fences) != 3:
        raise Reject("PROOF.md: expected three fenced tables")
    printed_rows = [tuple(int(t) for t in ln.split()[1:]) for ln in fences[0].splitlines() if ln.strip()]
    combined = {}
    for ln in fences[1].splitlines()[1:]:
        if not ln.strip():
            continue
        m = re.match(r"^(\S+)\s+((?:\d+ )*\d+)\s{2,}((?:\d+ )*\d+)\s*$", ln)
        if not m:
            raise Reject(f"PROOF.md combined table line not understood: {ln!r}")
        combined[m.group(1)] = ([int(t) for t in m.group(2).split()],
                                [int(t) for t in m.group(3).split()])
    detail = {}
    for ln in fences[2].splitlines()[1:]:
        if not ln.strip():
            continue
        parts = re.split(r"\s{2,}", ln.strip())
        if len(parts) != 4:
            raise Reject(f"PROOF.md detail table line not understood: {ln!r}")
        f = lambda s: [] if s == "-" else [int(t) for t in s.split()]
        detail[int(parts[0])] = (f(parts[1]), f(parts[2]), f(parts[3]))
    return printed_rows, combined, detail


def check_proof_tables(rows, md: str):
    printed_rows, combined, detail = parse_tables(md)
    if [tuple(r) for r in rows] != printed_rows:
        raise Reject("rows printed in PROOF.md differ from recipe.txt")

    def diffs(r):
        A = sorted(p for p in r if p < 96)
        B = sorted(p - 96 for p in r if 96 <= p < 192)
        dist = lambda a, b: min((a - b) % 96, (b - a) % 96)
        wa = sorted(dist(a, b) for a, b in itertools.combinations(A, 2))
        wb = sorted(dist(a, b) for a, b in itertools.combinations(B, 2))
        cr = sorted((b - a) % 96 for a in A for b in B)
        return wa, wb, cr

    # detail table, rows 2..6
    for n in range(2, 7):
        wa, wb, cr = diffs(rows[n - 1])
        if n not in detail or (wa, wb, cr) != tuple(sorted(x) for x in detail[n]):
            raise Reject(f"PROOF.md detail table wrong for row {n}")
    # combined first line: rows 2-6 pooled
    WA, WB, CR = [], [], []
    for n in range(2, 7):
        wa, wb, cr = diffs(rows[n - 1])
        WA += wa; WB += wb; CR += cr
    key = [k for k in combined if k.startswith("2")]
    if len(key) != 1:
        raise Reject("PROOF.md combined table: no line for rows 2-6")
    w, c = combined[key[0]]
    if sorted(WA) != sorted(w) or sorted(WB) != sorted(w):
        raise Reject("PROOF.md combined table: rows 2-6 within distances wrong")
    if sorted(CR) != sorted(c + [96 - e for e in c]):
        raise Reject("PROOF.md combined table: rows 2-6 cross differences wrong")
    all_w, all_c = list(w), list(c)
    for n in range(7, 14):
        wa, wb, cr = diffs(rows[n - 1])
        w, c = combined[str(n)]
        if sorted(wa + wb) != sorted(w):
            raise Reject(f"PROOF.md combined table: row {n} within distances wrong")
        if sorted(min(e, 96 - e) for e in cr) != sorted(c):
            raise Reject(f"PROOF.md combined table: row {n} cross differences wrong")
        all_w += w; all_c += c
    if sorted(all_w) != [d for d in range(1, 48) if d != 32]:
        raise Reject("PROOF.md: within column is not 1..47 minus 32")
    if sorted(all_c) != list(range(1, 48)):
        raise Reject("PROOF.md: cross column is not 1..47")
    return True


# --------------------------------------------------------------------------
def read(name):
    with open(name, "rb") as f:
        return f.read()


def run_all(blocks_path, recipe_path, proof_path, quiet=False):
    say = (lambda *a: None) if quiet else print
    data = read(blocks_path)
    blocks = parse_blocks(data)
    stats = check_design(blocks)
    say(f"A. {os.path.basename(blocks_path)} sha256 {hashlib.sha256(data).hexdigest()}")
    say(f"   {stats['blocks']} distinct blocks of five, every point in {stats['replication']} blocks")
    say(f"   {stats['pairs']} pairs tested: {stats['cross_once']} cross-group pairs exactly once, "
        f"{stats['within_absent']} within-group pairs absent")
    say(f"   groups derived from the blocks alone: {stats['groups']} triples, equal to the claimed partition")
    rows = parse_recipe(read(recipe_path))
    mine = expand(rows)
    if len(mine) != NBLOCKS or len(set(mine)) != NBLOCKS:
        raise Reject("my expansion of the recipe does not give 1,872 distinct blocks")
    if set(mine) != {frozenset(b) for b in blocks}:
        raise Reject("my expansion of the recipe differs from the block file")
    check_design([tuple(sorted(b)) for b in mine])
    say("B. my own expansion of recipe.txt gives the same 1,872 blocks as a set, and passes A on its own")
    check_differences(rows)
    say("C. difference argument recomputed from the 13 rows: every pair orbit covered exactly once")
    md = read(proof_path).decode("utf-8")
    check_proof_tables(rows, md)
    say("   rows and both difference tables printed in PROOF.md match the recipe")
    return blocks, rows


def selftest(blocks, rows):
    """Damaged and malformed inputs must all be rejected."""
    import random
    rng = random.Random(20261218)
    good = "".join(" ".join(map(str, b)) + "\n" for b in blocks).encode()
    assert parse_blocks(good) == blocks
    n = 0

    def must_reject(label, fn):
        nonlocal n
        try:
            fn()
        except Reject:
            n += 1
            return
        raise SystemExit(f"SELFTEST FAILED: accepted damaged input: {label}")

    lines = good.split(b"\n")[:-1]

    def text(ls):
        return b"\n".join(ls) + b"\n"

    def full(data):
        check_design(parse_blocks(data))

    # malformed text
    must_reject("empty", lambda: full(b""))
    must_reject("no final newline", lambda: full(good[:-1]))
    must_reject("extra blank line", lambda: full(good + b"\n"))
    must_reject("blank line inside", lambda: full(text(lines[:5] + [b""] + lines[5:])))
    must_reject("missing block", lambda: full(text(lines[:-1])))
    must_reject("extra block", lambda: full(text(lines + [lines[0]])))
    must_reject("duplicate replaces block", lambda: full(text(lines[:-1] + [lines[0]])))
    must_reject("leading zero", lambda: full(text([b"00 48 96 144 192"] + lines[1:])))
    must_reject("plus sign", lambda: full(text([b"+0 48 96 144 192"] + lines[1:])))
    must_reject("negative", lambda: full(text([b"-0 48 96 144 192"] + lines[1:])))
    must_reject("double space", lambda: full(text([b"0  48 96 144 192"] + lines[1:])))
    must_reject("tab", lambda: full(text([b"0\t48 96 144 192"] + lines[1:])))
    must_reject("trailing space", lambda: full(text([b"0 48 96 144 192 "] + lines[1:])))
    must_reject("leading space", lambda: full(text([b" 0 48 96 144 192"] + lines[1:])))
    must_reject("four points", lambda: full(text([b"0 48 96 144"] + lines[1:])))
    must_reject("six points", lambda: full(text([b"0 48 96 144 192 5"] + lines[1:])))
    must_reject("out of range 195", lambda: full(text([b"0 48 96 144 195"] + lines[1:])))
    must_reject("out of range 1000", lambda: full(text([b"0 48 96 144 1000"] + lines[1:])))
    must_reject("repeated point", lambda: full(text([b"0 48 96 144 144"] + lines[1:])))
    must_reject("comma", lambda: full(text([b"0,48,96,144,192"] + lines[1:])))
    must_reject("float", lambda: full(text([b"0 48 96 144 192.0"] + lines[1:])))
    must_reject("hex", lambda: full(text([b"0 48 96 144 0xC0"] + lines[1:])))
    must_reject("unicode digit", lambda: full(text([("0 48 96 144 19" + chr(0x662)).encode() + b""] + lines[1:])))
    must_reject("NUL", lambda: full(text([b"0 48 96 144 192\x00"] + lines[1:])))
    must_reject("mixed CRLF", lambda: full(text([lines[0] + b"\r"] + lines[1:])))
    must_reject("comment line", lambda: full(text([b"# 0 48 96 144 192"] + lines[1:])))
    assert parse_blocks(good.replace(b"\n", b"\r\n")) == blocks   # uniform CRLF is the same data

    # every single block removed in turn would be caught by the count; test
    # damage that keeps the block count and often the replication numbers
    B = [list(b) for b in blocks]

    def with_change(fn):
        C = [list(b) for b in B]
        fn(C)
        return [tuple(b) for b in C]

    # 1. replace one point of one block by another point (300 random trials)
    for _ in range(300):
        i = rng.randrange(NBLOCKS); j = rng.randrange(K)
        p = rng.choice([q for q in range(V) if q not in B[i]])
        def f(C, i=i, j=j, p=p): C[i][j] = p
        must_reject("single point replaced", lambda: check_design(with_change(f)))
    # 2. swap points between two disjoint blocks: replication numbers unchanged (300 trials)
    done = 0
    while done < 300:
        i, k = rng.randrange(NBLOCKS), rng.randrange(NBLOCKS)
        if i == k or set(B[i]) & set(B[k]):
            continue
        j, l = rng.randrange(K), rng.randrange(K)
        def f(C, i=i, j=j, k=k, l=l): C[i][j], C[k][l] = C[k][l], C[i][j]
        must_reject("swap between two blocks", lambda: check_design(with_change(f)))
        done += 1
    # 3. apply a transposition of two points to a single block's worth of the design:
    #    relabel two points in half of the blocks (keeps sizes and counts mostly)
    for _ in range(100):
        a, b = rng.sample(range(V), 2)
        def f(C, a=a, b=b):
            for blk in C[:NBLOCKS // 2]:
                for t in range(K):
                    if blk[t] == a: blk[t] = b
                    elif blk[t] == b: blk[t] = a
        ch = with_change(f)
        if {frozenset(x) for x in ch} == {frozenset(x) for x in blocks}:
            continue
        must_reject("partial relabelling", lambda: check_design(ch))
    # 4. a globally relabelled design is still a design, but its groups are not
    #    the claimed ones: must be rejected as not matching the stated partition
    def f(C):
        for blk in C:
            for t in range(K):
                if blk[t] == 0: blk[t] = 1
                elif blk[t] == 1: blk[t] = 0
    must_reject("global relabelling changes the groups", lambda: check_design(with_change(f)))
    # 5. damaged recipes: change one entry of one row (every row, every position, +1)
    for i in range(13):
        for j in range(K):
            R = [list(r) for r in rows]
            R[i][j] = R[i][j] + 1 if R[i][j] not in (95, 191, 194) else R[i][j] - 1
            if rows[i][j] == 193:
                # 193 -> 194 is the same design with 193 and 194 renamed (both
                # lie in one group), which is valid; confirm that, then damage
                # the entry to 192 instead.
                ex = expand([tuple(r) for r in R])
                check_design([tuple(sorted(b)) for b in ex])
                check_differences([tuple(r) for r in R])
                R[i][j] = 192
            def g(R=R):
                if len(set(R[i])) != K:
                    raise Reject("repeated point")
                ex = expand([tuple(r) for r in R])
                check_design([tuple(sorted(b)) for b in ex])
            must_reject(f"recipe row {i + 1} entry {j + 1} changed", g)
            def h(R=R):
                check_differences([tuple(r) for r in R])
            must_reject(f"difference proof, recipe row {i + 1} entry {j + 1} changed", h)
    # 6. wrong rule: no swap of 193/194, or no layer swap
    def wrong_T():
        global T
        keep = T
        try:
            T = lambda x: keep(x) if x < 192 else x
            ex = expand(rows)
            check_design([tuple(sorted(b)) for b in ex])
        finally:
            T = keep
    must_reject("rule without the 193/194 swap", wrong_T)
    return n


def main(argv):
    blocks_path = os.path.join(HERE, "blocks.txt")
    recipe_path = os.path.join(HERE, "recipe.txt")
    proof_path = os.path.join(HERE, "PROOF.md")
    if "--blocks" in argv:
        blocks_path = argv[argv.index("--blocks") + 1]
    try:
        blocks, rows = run_all(blocks_path, recipe_path, proof_path)
        if "--selftest" in argv:
            n = selftest(blocks, rows)
            print(f"D. selftest: {n} damaged or malformed inputs, all rejected")
    except Reject as e:
        print("REJECTED:", e)
        return 1
    print("PASS: 5-GDD of type 3^65 verified")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
