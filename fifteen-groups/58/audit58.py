#!/usr/bin/env python3
"""Independent verifier for an index-one 5-GDD of type g^15.

Written directly from the mathematical definition without reading any finder code:
  - 15g points labelled 0 .. 15g-1, partitioned into 15 teams by x mod 15
    (each team of exact size g).
  - Blocks of size 5 with 5 points from 5 distinct teams.
  - Every unordered pair of points from distinct teams lies in exactly one block.
  - No pair of points from the same team lies in any block.

Checks every one of the C(15g, 2) pairs explicitly using an unreduced pair table
(no symmetry assumptions), cross-checks via an independent per-point neighbor pass,
verifies strict canonical file formatting and SHA-256 digest, and runs positive
and negative (including degree- and team-preserving trade) self-tests.
"""

from __future__ import annotations

import argparse
from array import array
import hashlib
from pathlib import Path
import random
import sys
import time


class AuditError(ValueError):
    """Raised when a candidate file or block collection fails any GDD check."""


def parse_block_bytes(
    raw: bytes,
    g: int = 58,
    u: int = 15,
    k: int = 5,
    require_sorted_lines: bool = True,
) -> tuple[list[tuple[int, ...]], str]:
    """Strictly parse canonical LF text format and return (blocks, sha256_hex)."""
    sha256 = hashlib.sha256(raw).hexdigest()
    if b"\r" in raw:
        raise AuditError("CRLF or CR byte detected; file must use LF line endings only")
    if not raw.endswith(b"\n"):
        raise AuditError("File must end with a single LF newline")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError as exc:
        raise AuditError(f"Non-ASCII byte in block file: {exc}") from exc

    lines = text.split("\n")[:-1]  # strip trailing empty entry after final LF
    v = u * g
    blocks: list[tuple[int, ...]] = []
    prev_block: tuple[int, ...] | None = None

    for lineno, line in enumerate(lines, start=1):
        if not line:
            raise AuditError(f"Line {lineno}: blank line")
        if line != line.strip() or "  " in line or "\t" in line:
            raise AuditError(f"Line {lineno}: non-canonical whitespace: {line!r}")
        parts = line.split(" ")
        if len(parts) != k:
            raise AuditError(f"Line {lineno}: expected {k} tokens, got {len(parts)}")
        vals: list[int] = []
        for tok in parts:
            if not tok.isdigit():
                raise AuditError(f"Line {lineno}: non-digit token {tok!r}")
            val = int(tok)
            if str(val) != tok:
                raise AuditError(f"Line {lineno}: non-canonical integer token {tok!r}")
            if not (0 <= val < v):
                raise AuditError(f"Line {lineno}: point {val} outside [0, {v - 1}]")
            vals.append(val)
        for i in range(k - 1):
            if vals[i] >= vals[i + 1]:
                raise AuditError(f"Line {lineno}: block points not strictly increasing: {vals}")
        blk = tuple(vals)
        if require_sorted_lines and prev_block is not None and blk <= prev_block:
            raise AuditError(
                f"Line {lineno}: blocks not in strictly increasing order ({prev_block} then {blk})"
            )
        prev_block = blk
        blocks.append(blk)

    return blocks, sha256


def verify_gdd(
    blocks: list[tuple[int, ...]],
    g: int = 58,
    u: int = 15,
    k: int = 5,
    teams: list[int] | tuple[int, ...] | None = None,
) -> dict[str, int]:
    """Verify an index-one k-GDD of type g^u directly from the definition."""
    v = u * g
    if teams is None:
        teams = tuple(x % u for x in range(v))
    if len(teams) != v:
        raise AuditError(f"Team table length {len(teams)} != {v}")

    team_sizes = [0] * u
    for x, t in enumerate(teams):
        if not isinstance(t, int) or not (0 <= t < u):
            raise AuditError(f"Point {x} has invalid team {t!r}")
        team_sizes[t] += 1
    if any(sz != g for sz in team_sizes):
        raise AuditError(f"Team sizes are not all {g}: {team_sizes}")

    total_pairs = v * (v - 1) // 2
    expected_teammate_pairs = u * g * (g - 1) // 2
    expected_cross_pairs = u * (u - 1) * g * g // 2
    assert expected_teammate_pairs + expected_cross_pairs == total_pairs

    pair_per_block = k * (k - 1) // 2
    if expected_cross_pairs % pair_per_block != 0:
        raise AuditError(
            f"Cross pair count {expected_cross_pairs} not divisible by C({k},2)={pair_per_block}"
        )
    expected_blocks = expected_cross_pairs // pair_per_block

    cross_partners_per_point = (u - 1) * g
    if cross_partners_per_point % (k - 1) != 0:
        raise AuditError(
            f"Cross partners per point {cross_partners_per_point} not divisible by {k - 1}"
        )
    expected_degree = cross_partners_per_point // (k - 1)

    if len(blocks) != expected_blocks:
        raise AuditError(f"Block count {len(blocks)} != expected {expected_blocks}")

    # Pass 1: explicit v x v pair multiplicity table (zero symmetry used) + uniqueness check.
    seen_blocks: set[tuple[int, ...]] = set()
    pair_table = array("I", [0]) * (v * v)
    degree = [0] * v

    for idx, blk in enumerate(blocks):
        if len(blk) != k:
            raise AuditError(f"Block {idx}: size {len(blk)} != {k}")
        for x in blk:
            if not isinstance(x, int) or not (0 <= x < v):
                raise AuditError(f"Block {idx}: point {x!r} outside [0, {v - 1}]")
        canon = tuple(sorted(blk))
        if len(set(canon)) != k:
            raise AuditError(f"Block {idx}: duplicate point in {blk}")
        if canon in seen_blocks:
            raise AuditError(f"Block {idx}: duplicate block {canon}")
        seen_blocks.add(canon)

        blk_teams = {teams[x] for x in canon}
        if len(blk_teams) != k:
            raise AuditError(f"Block {idx}: points do not lie in {k} distinct teams: {canon}")

        for i in range(k):
            a = canon[i]
            degree[a] += 1
            row_a = a * v
            for j in range(i + 1, k):
                b = canon[j]
                pair_table[row_a + b] += 1
                pair_table[b * v + a] += 1

    # Check every point degree explicitly.
    bad_deg = [(x, d) for x, d in enumerate(degree) if d != expected_degree]
    if bad_deg:
        raise AuditError(
            f"{len(bad_deg)} points have wrong degree (expected {expected_degree}); first: {bad_deg[:5]}"
        )

    # Check every one of the C(v, 2) unordered pairs explicitly.
    teammate_checked = 0
    cross_checked = 0
    teammate_bad = 0
    cross_missing = 0
    cross_multi = 0
    first_bad: tuple[str, int, int, int] | None = None

    for a in range(v):
        ta = teams[a]
        row_a = a * v
        for b in range(a + 1, v):
            cnt = pair_table[row_a + b]
            if pair_table[b * v + a] != cnt:
                raise AuditError(f"Internal symmetry mismatch at ({a}, {b})")
            if ta == teams[b]:
                teammate_checked += 1
                if cnt != 0:
                    teammate_bad += 1
                    if first_bad is None:
                        first_bad = ("teammate_present", a, b, cnt)
            else:
                cross_checked += 1
                if cnt == 0:
                    cross_missing += 1
                    if first_bad is None:
                        first_bad = ("cross_missing", a, b, cnt)
                elif cnt > 1:
                    cross_multi += 1
                    if first_bad is None:
                        first_bad = ("cross_repeated", a, b, cnt)

    if teammate_checked != expected_teammate_pairs or cross_checked != expected_cross_pairs:
        raise AuditError(
            f"Pair partition mismatch: teammate={teammate_checked}, cross={cross_checked}"
        )
    if teammate_bad or cross_missing or cross_multi:
        raise AuditError(
            f"Pair coverage failure: teammate_present={teammate_bad}, "
            f"cross_missing={cross_missing}, cross_repeated={cross_multi}, first={first_bad}"
        )

    # Pass 2: completely independent point-centric adjacency verification.
    adj: list[list[int]] = [[] for _ in range(v)]
    for blk in blocks:
        for i in range(k):
            a = blk[i]
            adj_a = adj[a]
            for j in range(k):
                if i != j:
                    adj_a.append(blk[j])

    for x in range(v):
        nbrs = adj[x]
        if len(nbrs) != cross_partners_per_point:
            raise AuditError(
                f"Point {x}: partner count {len(nbrs)} != {cross_partners_per_point}"
            )
        nbr_set = set(nbrs)
        if len(nbr_set) != cross_partners_per_point:
            raise AuditError(f"Point {x}: repeated partner detected in adjacency pass")
        tx = teams[x]
        if any(teams[y] == tx for y in nbr_set):
            raise AuditError(f"Point {x}: teammate found in adjacency pass")
        if x in nbr_set:
            raise AuditError(f"Point {x}: self-loop found in adjacency pass")

    return {
        "g": g,
        "u": u,
        "k": k,
        "points": v,
        "blocks": len(blocks),
        "degree": expected_degree,
        "total_pairs": total_pairs,
        "cross_pairs_once": cross_checked,
        "teammate_pairs_absent": teammate_checked,
    }


def _expect_fail(label: str, fn) -> None:
    try:
        fn()
    except AuditError:
        return
    raise AssertionError(f"Negative test {label!r} UNEXPECTEDLY PASSED!")


def run_self_tests(
    blocks: list[tuple[int, ...]],
    raw: bytes,
    g: int = 58,
    u: int = 15,
) -> dict[str, int]:
    """Test that our checker rejects malformed, incomplete, and count-preserving
    corruptions while accepting valid relabellings."""
    v = u * g
    teams = tuple(x % u for x in range(v))
    rng = random.Random(20261219)
    neg_count = 0

    # 1. File format corruptions.
    lines = raw.decode("ascii").splitlines()
    format_cases: list[tuple[str, bytes]] = [
        ("crlf", raw.replace(b"\n", b"\r\n", 1)),
        ("no_trailing_lf", raw[:-1]),
        ("blank_line", raw + b"\n"),
        ("leading_zero", ("0" + lines[0] + "\n" + "\n".join(lines[1:]) + "\n").encode("ascii")),
        ("extra_space", (lines[0].replace(" ", "  ", 1) + "\n" + "\n".join(lines[1:]) + "\n").encode("ascii")),
        ("short_block_4", (" ".join(lines[0].split()[:4]) + "\n" + "\n".join(lines[1:]) + "\n").encode("ascii")),
        ("long_block_6", (lines[0] + " 869\n" + "\n".join(lines[1:]) + "\n").encode("ascii")),
        ("unsorted_block", (" ".join(reversed(lines[0].split())) + "\n" + "\n".join(lines[1:]) + "\n").encode("ascii")),
        ("unsorted_lines", ("\n".join([lines[1], lines[0]] + lines[2:]) + "\n").encode("ascii")),
        ("out_of_range_high", (f"0 1 2 3 {v}\n" + "\n".join(lines[1:]) + "\n").encode("ascii")),
        ("non_integer", ("0 1 2 3 x\n" + "\n".join(lines[1:]) + "\n").encode("ascii")),
    ]
    for name, payload in format_cases:
        _expect_fail(f"format:{name}", lambda p=payload: parse_block_bytes(p, g=g, u=u))
        neg_count += 1

    # 2. Structural corruptions.
    _expect_fail("drop_one_block", lambda: verify_gdd(blocks[:-1], g=g, u=u))
    neg_count += 1
    _expect_fail("duplicate_extra_block", lambda: verify_gdd(blocks + [blocks[0]], g=g, u=u))
    neg_count += 1
    _expect_fail(
        "replace_with_duplicate",
        lambda: verify_gdd([blocks[1]] + blocks[1:], g=g, u=u),
    )
    neg_count += 1

    # 3. Single-point substitutions (same team and wrong team).
    b0 = list(blocks[0])
    # Same-team substitution: keeps block teams valid and block count valid.
    alt_same_team = (b0[0] + u) % v
    bad_blk = tuple(sorted([alt_same_team] + b0[1:]))
    _expect_fail("single_point_same_team", lambda: verify_gdd([bad_blk] + blocks[1:], g=g, u=u))
    neg_count += 1
    # Teammate collision inside block:
    bad_blk2 = tuple(sorted([(b0[1] + u) % v] + b0[1:]))
    _expect_fail("teammate_collision", lambda: verify_gdd([bad_blk2] + blocks[1:], g=g, u=u))
    neg_count += 1

    # 4. Wrong team partitions.
    _expect_fail(
        "contiguous_teams",
        lambda: verify_gdd(blocks, g=g, u=u, teams=[x // g for x in range(v)]),
    )
    neg_count += 1
    swapped_teams = list(teams)
    swapped_teams[0], swapped_teams[1] = swapped_teams[1], swapped_teams[0]
    _expect_fail(
        "swapped_two_points_teams",
        lambda: verify_gdd(blocks, g=g, u=u, teams=swapped_teams),
    )
    neg_count += 1

    # 5. Count-, degree-, and team-profile-preserving teammate trades (20 distinct trades).
    # Swap two distinct points of the same team between two blocks B1, B2.
    # Every point still has exact degree 203, every block has 5 distinct teams, all blocks distinct.
    block_set = set(blocks)
    teammate_trades_tested = 0
    for _ in range(500):
        if teammate_trades_tested >= 20:
            break
        i = rng.randrange(len(blocks))
        j = rng.randrange(len(blocks))
        if i == j:
            continue
        bi, bj = blocks[i], blocks[j]
        ti = {teams[x]: x for x in bi}
        tj = {teams[x]: x for x in bj}
        common = [t for t in ti if t in tj and ti[t] != tj[t]]
        if not common:
            continue
        t = rng.choice(common)
        pi, pj = ti[t], tj[t]
        nbi = tuple(sorted(pj if x == pi else x for x in bi))
        nbj = tuple(sorted(pi if x == pj else x for x in bj))
        if nbi == nbj or nbi in block_set or nbj in block_set:
            continue
        mutated = list(blocks)
        mutated[i] = nbi
        mutated[j] = nbj
        _expect_fail(f"teammate_trade_{teammate_trades_tested}", lambda m=mutated: verify_gdd(m, g=g, u=u))
        teammate_trades_tested += 1
        neg_count += 1
    assert teammate_trades_tested == 20

    # 6. Double-team trades between two blocks sharing >= 2 teams (10 distinct trades).
    double_trades_tested = 0
    for _ in range(1000):
        if double_trades_tested >= 10:
            break
        i = rng.randrange(len(blocks))
        j = rng.randrange(len(blocks))
        if i == j:
            continue
        bi, bj = blocks[i], blocks[j]
        ti = {teams[x]: x for x in bi}
        tj = {teams[x]: x for x in bj}
        common = [t for t in ti if t in tj and ti[t] != tj[t]]
        if len(common) < 2:
            continue
        t1, t2 = rng.sample(common, 2)
        p1i, p1j = ti[t1], tj[t1]
        p2i, p2j = ti[t2], tj[t2]
        nbi = tuple(sorted({p1i: p1j, p2i: p2j}.get(x, x) for x in bi))
        nbj = tuple(sorted({p1j: p1i, p2j: p2i}.get(x, x) for x in bj))
        if nbi == nbj or nbi in block_set or nbj in block_set:
            continue
        mutated = list(blocks)
        mutated[i] = nbi
        mutated[j] = nbj
        _expect_fail(f"double_trade_{double_trades_tested}", lambda m=mutated: verify_gdd(m, g=g, u=u))
        double_trades_tested += 1
        neg_count += 1
    assert double_trades_tested == 10

    # 7. 3-block cyclic teammate trade preserving all degrees and team profiles (5 distinct).
    triple_trades_tested = 0
    for _ in range(1000):
        if triple_trades_tested >= 5:
            break
        i, j, l = rng.sample(range(len(blocks)), 3)
        bi, bj, bl = blocks[i], blocks[j], blocks[l]
        ti = {teams[x]: x for x in bi}
        tj = {teams[x]: x for x in bj}
        tl = {teams[x]: x for x in bl}
        common = [t for t in ti if t in tj and t in tl and len({ti[t], tj[t], tl[t]}) == 3]
        if not common:
            continue
        t = rng.choice(common)
        pi, pj, pl = ti[t], tj[t], tl[t]
        nbi = tuple(sorted(pj if x == pi else x for x in bi))
        nbj = tuple(sorted(pl if x == pj else x for x in bj))
        nbl = tuple(sorted(pi if x == pl else x for x in bl))
        if len({nbi, nbj, nbl}) < 3 or any(b in block_set for b in (nbi, nbj, nbl)):
            continue
        mutated = list(blocks)
        mutated[i], mutated[j], mutated[l] = nbi, nbj, nbl
        _expect_fail(f"triple_trade_{triple_trades_tested}", lambda m=mutated: verify_gdd(m, g=g, u=u))
        triple_trades_tested += 1
        neg_count += 1
    assert triple_trades_tested == 5

    # 8. Positive test: random valid relabelling (permute teams + permute points within each team).
    team_perm = list(range(u))
    rng.shuffle(team_perm)
    point_map = [0] * v
    for t in range(u):
        members = [t + u * q for q in range(g)]
        dest_t = team_perm[t]
        dest_members = [dest_t + u * q for q in range(g)]
        rng.shuffle(dest_members)
        for src, dst in zip(members, dest_members):
            point_map[src] = dst
    relabelled = sorted(tuple(sorted(point_map[x] for x in blk)) for blk in blocks)
    res = verify_gdd(relabelled, g=g, u=u)
    assert res["blocks"] == len(blocks)

    return {
        "negative_tests_rejected": neg_count,
        "teammate_trades_rejected": teammate_trades_tested,
        "double_trades_rejected": double_trades_tested,
        "triple_trades_rejected": triple_trades_tested,
        "positive_relabelling_accepted": 1,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Independent definition-level checker for 5-GDD(g^15).")
    parser.add_argument(
        "path",
        nargs="?",
        default=str(Path(__file__).resolve().with_name("blocks_58_15.txt")),
        help="Path to sorted LF block list (default: blocks_58_15.txt alongside this script)",
    )
    parser.add_argument("--g", type=int, default=58, help="Team size g (default: 58)")
    parser.add_argument("--u", type=int, default=15, help="Number of teams u (default: 15)")
    parser.add_argument("--sha256", default=None, help="Optional expected SHA-256 hex digest")
    parser.add_argument("--no-selftest", action="store_true", help="Skip negative/positive self-tests")
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    raw = Path(args.path).read_bytes()
    blocks, sha256 = parse_block_bytes(raw, g=args.g, u=args.u)
    if args.sha256 is not None and sha256 != args.sha256.lower():
        raise AuditError(f"SHA-256 mismatch: got {sha256}, expected {args.sha256.lower()}")

    stats = verify_gdd(blocks, g=args.g, u=args.u)
    t1 = time.perf_counter()
    print(f"PASS {args.path}")
    print(f"  bytes: {len(raw)}")
    print(f"  sha256: {sha256}")
    print(
        f"  type: {stats['g']}^{stats['u']}  points={stats['points']}  "
        f"blocks={stats['blocks']}  degree={stats['degree']}"
    )
    print(
        f"  pairs: total={stats['total_pairs']}  "
        f"cross_once={stats['cross_pairs_once']}  "
        f"teammate_absent={stats['teammate_pairs_absent']}"
    )
    print(f"  verify_time: {t1 - t0:.2f}s")

    if not args.no_selftest:
        st0 = time.perf_counter()
        st = run_self_tests(blocks, raw, g=args.g, u=args.u)
        st1 = time.perf_counter()
        print(
            f"  selftests: {st['negative_tests_rejected']} corruptions rejected "
            f"(incl. {st['teammate_trades_rejected']} teammate trades, "
            f"{st['double_trades_rejected']} double-team trades, "
            f"{st['triple_trades_rejected']} 3-block cyclic trades), "
            f"{st['positive_relabelling_accepted']} random relabelling accepted "
            f"in {st1 - st0:.2f}s"
        )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except AuditError as err:
        print(f"FAIL: {err}", file=sys.stderr)
        raise SystemExit(1)
