"""Exact checker for an index-one 5-GDD of type g^15 (fifteen teams of g, groups of five).

It works from the problem's definition only and uses no symmetry in the test:
every block is listed explicitly, and every one of the C(15g, 2) pairs of points is counted.

Input (JSON), either
  {"g": g, "teams": [[...], ...], "blocks": [[5 points], ...]}                       explicit list, or
  {"g": g, "N": 15g, "base_blocks": [...], "short_blocks": [...],
   "full_orbit_len": L, "short_orbit_len": S}                                         recipe:
      points 0..N-1, team of x = x mod 15, block B -> B + 2j (mod N),
      j < L for base blocks and j < S for short blocks.

Usage: python -I check_gdd.py design.json [--selftest]
Exit code 0 only if the design passes (and, with --selftest, every corruption is rejected).
"""
import json
import sys
from itertools import combinations


def expand(obj):
    g = obj["g"]
    n = 15 * g
    if "blocks" in obj:
        teams = obj.get("teams")
        team_of = [None] * n
        if teams is None:
            team_of = [x % 15 for x in range(n)]
        else:
            for ti, t in enumerate(teams):
                for x in t:
                    if team_of[x] is not None:
                        raise ValueError("point in two teams")
                    team_of[x] = ti
        return g, n, team_of, [list(b) for b in obj["blocks"]]
    if obj.get("N") != n:
        raise ValueError("N must be 15g")
    team_of = [x % 15 for x in range(n)]
    blocks = []
    for b in obj["base_blocks"]:
        for j in range(obj["full_orbit_len"]):
            blocks.append([(x + 2 * j) % n for x in b])
    for b in obj.get("short_blocks", []):
        for j in range(obj["short_orbit_len"]):
            blocks.append([(x + 2 * j) % n for x in b])
    return g, n, team_of, blocks


def check(g, n, team_of, blocks):
    """Return (ok, message)."""
    if not isinstance(g, int) or g <= 0 or n != 15 * g:
        return False, "bad g"
    if len(team_of) != n or any(t is None for t in team_of):
        return False, "team map incomplete"
    sizes = {}
    for t in team_of:
        sizes[t] = sizes.get(t, 0) + 1
    if len(sizes) != 15 or any(v != g for v in sizes.values()):
        return False, "teams are not fifteen of size g"
    if 2 * len(blocks) != 21 * g * g:
        return False, f"block count {len(blocks)} != 21g^2/2"
    seen = set()
    cover = [bytearray(n) for _ in range(n)]
    deg = [0] * n
    for b in blocks:
        if len(b) != 5:
            return False, "block not of size 5"
        for x in b:
            if not isinstance(x, int) or isinstance(x, bool) or x < 0 or x >= n:
                return False, "point out of range"
        if len(set(b)) != 5:
            return False, "repeated point in a block"
        if len({team_of[x] for x in b}) != 5:
            return False, "two teammates in a block"
        key = tuple(sorted(b))
        if key in seen:
            return False, "repeated block"
        seen.add(key)
        for x in b:
            deg[x] += 1
        for x, y in combinations(key, 2):
            if cover[x][y] >= 1:
                return False, f"pair {x},{y} covered twice"
            cover[x][y] += 1
    if any(2 * d != 7 * g for d in deg):
        return False, "a point is not in 7g/2 blocks"
    cross = mates = total = 0
    for x in range(n):
        row = cover[x]
        for y in range(x + 1, n):
            total += 1
            if team_of[x] == team_of[y]:
                mates += 1
                if row[y] != 0:
                    return False, f"teammates {x},{y} together"
            else:
                cross += 1
                if row[y] != 1:
                    return False, f"cross pair {x},{y} covered {row[y]} times"
    if total != n * (n - 1) // 2 or cross != 105 * g * g or 2 * mates != 15 * g * (g - 1):
        return False, "pair totals wrong"
    return True, (f"PASS: 5-GDD of type {g}^15: {n} points, {len(blocks)} blocks, {7 * g // 2} blocks per point, "
                  f"{cross} cross pairs each once, {mates} teammate pairs absent, {total} pairs examined")


def selftest(g, n, team_of, blocks):
    """Corruptions that must all be rejected, including ones that keep every count."""
    bad = []

    def expect_fail(name, bl, tm=None):
        ok, _ = check(g, n, tm if tm is not None else team_of, bl)
        if ok:
            bad.append(name)

    expect_fail("drop a block", blocks[1:])
    expect_fail("duplicate a block", blocks[1:] + [blocks[1]])
    b0 = list(blocks[0])
    other = next(x for x in range(n) if x not in b0 and team_of[x] not in {team_of[y] for y in b0})
    expect_fail("change one point", [[other] + b0[1:]] + blocks[1:])
    # count-preserving: swap one point between two disjoint blocks (block count and point degrees unchanged)
    for i in range(1, len(blocks)):
        b1 = list(blocks[i])
        if not set(b0) & set(b1):
            x, y = b0[0], b1[0]
            if team_of[x] not in {team_of[z] for z in b1[1:]} and team_of[y] not in {team_of[z] for z in b0[1:]}:
                expect_fail("swap points between two blocks", [[y] + b0[1:], [x] + b1[1:]] + blocks[1:i] + blocks[i + 1:])
                break
    # count-preserving: relabel two points of different teams inside the block list only
    p, q = 0, next(x for x in range(n) if team_of[x] != team_of[0])
    sw = {p: q, q: p}
    expect_fail("transpose two points from different teams", [[sw.get(x, x) for x in b] for b in blocks])
    expect_fail("short block", [b0[:4]] + blocks[1:])
    expect_fail("repeated point", [[b0[0]] + b0[:4]] + blocks[1:])
    expect_fail("out of range", [[n] + b0[1:]] + blocks[1:])
    tm = list(team_of)
    tm[0], tm[1] = tm[1], tm[0]
    expect_fail("swap the teams of two points", blocks, tm)
    return bad


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    with open(args[0], "r", encoding="utf-8") as f:
        obj = json.load(f)
    g, n, team_of, blocks = expand(obj)
    ok, msg = check(g, n, team_of, blocks)
    print(msg if ok else "FAIL: " + msg)
    if not ok:
        return 1
    if "--selftest" in sys.argv:
        bad = selftest(g, n, team_of, blocks)
        if bad:
            print("SELFTEST FAIL: accepted corruptions: " + ", ".join(bad))
            return 1
        print("selftest: all corruptions rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
