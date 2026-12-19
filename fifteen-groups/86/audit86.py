#!/usr/bin/env python3
"""Independent exact checker for an index-one 5-GDD of type g^15.

Written from the mathematical definition alone before inspecting finder code.
Checks raw ASCII/LF formatting, canonical ordering, point degrees, and every
single one of the C(15g, 2) unordered pairs in an explicit table with no use
of symmetry or algebraic shortcuts.
"""

from __future__ import annotations

import hashlib
import random
import re
import sys
from pathlib import Path

LINE_RE = re.compile(rb"^(?:0|[1-9][0-9]*)(?: (?:0|[1-9][0-9]*)){4}$")


class AuditError(ValueError):
    """Raised when a candidate block list fails any formatting or GDD check."""


def parse_strict_bytes(raw: bytes, v: int) -> list[tuple[int, int, int, int, int]]:
    """Parse raw file bytes under strict canonical ASCII/LF rules."""
    if not raw:
        raise AuditError("empty file")
    if b"\r" in raw:
        raise AuditError("CR byte (0x0d) present; LF-only required")
    if not raw.endswith(b"\n"):
        raise AuditError("missing trailing LF")

    lines = raw[:-1].split(b"\n")
    blocks: list[tuple[int, int, int, int, int]] = []
    prev: tuple[int, int, int, int, int] | None = None

    for line_no, line in enumerate(lines, start=1):
        if not LINE_RE.match(line):
            raise AuditError(f"line {line_no}: malformed ASCII canonical 5-tuple")
        nums = tuple(int(tok) for tok in line.split(b" "))
        a, b, c, d, e = nums
        if not (0 <= a < b < c < d < e < v):
            raise AuditError(f"line {line_no}: points not strictly increasing in 0..{v - 1}: {nums}")
        if prev is not None and nums <= prev:
            raise AuditError(f"line {line_no}: blocks not strictly sorted ({nums} <= {prev})")
        prev = nums
        blocks.append(nums)

    return blocks


def verify_blocks(
    blocks: list[tuple[int, int, int, int, int]],
    g: int,
    u: int = 15,
    groups: list[int] | None = None,
) -> dict[str, int]:
    """Verify every combinatorial axiom of an index-one 5-GDD of type g^u directly."""
    v = u * g
    if (u * (u - 1) * g * g) % 20 != 0:
        raise AuditError(f"admissibility failed for type {g}^{u}")
    if ((u - 1) * g) % 4 != 0:
        raise AuditError(f"degree divisibility failed for type {g}^{u}")

    expected_blocks = (u * (u - 1) * g * g) // 20
    expected_degree = ((u - 1) * g) // 4
    expected_cross_pairs = (u * (u - 1) * g * g) // 2
    expected_same_pairs = (u * g * (g - 1)) // 2
    total_pairs = (v * (v - 1)) // 2
    assert expected_cross_pairs + expected_same_pairs == total_pairs

    if groups is None:
        groups = [x % u for x in range(v)]
    if len(groups) != v:
        raise AuditError(f"group table length {len(groups)} != {v}")

    group_sizes = [0] * u
    for x, grp in enumerate(groups):
        if not (0 <= grp < u):
            raise AuditError(f"point {x} has invalid group {grp}")
        group_sizes[grp] += 1
    for grp, sz in enumerate(group_sizes):
        if sz != g:
            raise AuditError(f"group {grp} has size {sz}, expected {g}")

    if len(blocks) != expected_blocks:
        raise AuditError(f"block count {len(blocks)} != expected {expected_blocks}")

    seen_blocks: set[tuple[int, int, int, int, int]] = set()
    degrees = [0] * v
    pair_counts = bytearray(total_pairs)
    pair_overflow = 0

    # Row start offsets for strictly upper triangular indexing of (x, y), 0 <= x < y < v:
    # idx(x, y) = x * (2v - x - 1) // 2 + (y - x - 1)
    row_offset = [x * (2 * v - x - 1) // 2 - x - 1 for x in range(v)]

    for idx_b, blk in enumerate(blocks):
        if len(blk) != 5:
            raise AuditError(f"block {idx_b}: size {len(blk)} != 5")
        canon = tuple(sorted(blk))
        if len(set(canon)) != 5:
            raise AuditError(f"block {idx_b}: repeated point in {blk}")
        if canon[0] < 0 or canon[-1] >= v:
            raise AuditError(f"block {idx_b}: point out of range in {blk}")
        if canon in seen_blocks:
            raise AuditError(f"block {idx_b}: duplicate block {canon}")
        seen_blocks.add(canon)

        b_groups = {groups[p] for p in canon}
        if len(b_groups) != 5:
            raise AuditError(f"block {idx_b}: shares a group in {canon}")

        for p in canon:
            degrees[p] += 1

        for i in range(5):
            xi = canon[i]
            base = row_offset[xi]
            for j in range(i + 1, 5):
                pos = base + canon[j]
                c = pair_counts[pos]
                if c < 255:
                    pair_counts[pos] = c + 1
                else:
                    pair_overflow += 1

    if pair_overflow:
        raise AuditError(f"{pair_overflow} pair counter overflows")

    bad_degrees = [(p, d) for p, d in enumerate(degrees) if d != expected_degree]
    if bad_degrees:
        raise AuditError(f"{len(bad_degrees)} points have wrong degree; first: {bad_degrees[0]}")

    same_zero = 0
    same_nonzero = 0
    cross_one = 0
    cross_zero = 0
    cross_multi = 0
    first_bad: tuple[int, int, int, str] | None = None

    pos = 0
    for x in range(v):
        gx = groups[x]
        for y in range(x + 1, v):
            cnt = pair_counts[pos]
            pos += 1
            if gx == groups[y]:
                if cnt == 0:
                    same_zero += 1
                else:
                    same_nonzero += 1
                    if first_bad is None:
                        first_bad = (x, y, cnt, "same-group pair covered")
            else:
                if cnt == 1:
                    cross_one += 1
                elif cnt == 0:
                    cross_zero += 1
                    if first_bad is None:
                        first_bad = (x, y, cnt, "cross-group pair missing")
                else:
                    cross_multi += 1
                    if first_bad is None:
                        first_bad = (x, y, cnt, "cross-group pair covered multiple times")

    assert pos == total_pairs
    if first_bad is not None:
        raise AuditError(
            f"pair coverage failed: same_nonzero={same_nonzero}, cross_zero={cross_zero}, "
            f"cross_multi={cross_multi}; first={first_bad}"
        )

    assert same_zero == expected_same_pairs
    assert cross_one == expected_cross_pairs

    return {
        "g": g,
        "u": u,
        "v": v,
        "blocks": len(blocks),
        "degree": expected_degree,
        "total_pairs": total_pairs,
        "cross_pairs_once": cross_one,
        "same_pairs_absent": same_zero,
    }


def audit_bytes(raw: bytes, g: int, u: int = 15) -> dict[str, object]:
    blocks = parse_strict_bytes(raw, u * g)
    stats = verify_blocks(blocks, g, u)
    stats["bytes"] = len(raw)
    stats["sha256"] = hashlib.sha256(raw).hexdigest()
    return stats


def serialize_blocks(blocks: list[tuple[int, int, int, int, int]]) -> bytes:
    ordered = sorted(tuple(sorted(b)) for b in blocks)
    return b"".join(f"{a} {b} {c} {d} {e}\n".encode("ascii") for a, b, c, d, e in ordered)


def run_selftest(raw: bytes, g: int, u: int = 15) -> dict[str, int]:
    """Run comprehensive negative corruption tests and valid relabelling tests."""
    v = u * g
    blocks = parse_strict_bytes(raw, v)
    rng = random.Random(2026121986)

    def must_reject(name: str, fn) -> None:
        try:
            fn()
        except AuditError:
            return
        raise AssertionError(f"negative test FAILED to reject: {name}")

    neg_count = 0

    # 1. Strict byte/format corruptions (16 cases)
    format_cases: list[tuple[str, bytes]] = [
        ("empty_file", b""),
        ("crlf_first_line", raw.replace(b"\n", b"\r\n", 1)),
        ("missing_trailing_lf", raw[:-1]),
        ("extra_trailing_lf", raw + b"\n"),
        ("leading_zero", b"0" + raw),
        ("leading_space", b" " + raw),
        ("trailing_space", raw.replace(b"\n", b" \n", 1)),
        ("double_space", raw.replace(b" ", b"  ", 1)),
        ("tab_separator", raw.replace(b" ", b"\t", 1)),
        ("non_ascii_byte", b"\xff" + raw[1:]),
        ("four_point_line", b"0 1 2 3\n" + raw.split(b"\n", 1)[1]),
        ("six_point_line", b"0 1 2 3 4 5\n" + raw.split(b"\n", 1)[1]),
        ("negative_int", b"-1 1 2 3 4\n" + raw.split(b"\n", 1)[1]),
        ("point_out_of_range", f"0 1 2 3 {v}\n".encode("ascii") + raw.split(b"\n", 1)[1]),
    ]
    # Unsorted within a block and unsorted file lines
    first_line, rest = raw.split(b"\n", 1)
    toks = first_line.split(b" ")
    format_cases.append(("unsorted_block_internal", b" ".join([toks[1], toks[0], toks[2], toks[3], toks[4]]) + b"\n" + rest))
    second_line, rest2 = rest.split(b"\n", 1)
    format_cases.append(("unsorted_line_order", second_line + b"\n" + first_line + b"\n" + rest2))

    for name, bad_raw in format_cases:
        must_reject(name, lambda b=bad_raw: audit_bytes(b, g, u))
        neg_count += 1

    # 2. Structural corruptions on block list (6 cases)
    must_reject("drop_one_block", lambda: verify_blocks(blocks[:-1], g, u))
    neg_count += 1
    must_reject("duplicate_one_block_extra", lambda: verify_blocks(blocks + [blocks[0]], g, u))
    neg_count += 1
    must_reject("replace_with_duplicate_block", lambda: verify_blocks(blocks[:-1] + [blocks[0]], g, u))
    neg_count += 1
    # Extra distinct valid-team block
    must_reject("add_extra_distinct_block", lambda: verify_blocks(blocks + [(0, 1, 2, 3, 4)], g, u))
    neg_count += 1
    # Repeated point inside block
    b0 = blocks[0]
    must_reject("duplicate_point_in_block", lambda: verify_blocks([(b0[0], b0[0], b0[2], b0[3], b0[4])] + blocks[1:], g, u))
    neg_count += 1
    # Same-group point substitution in one block
    same_pt = (b0[0] + u) % v
    must_reject("same_group_pair_in_block", lambda: verify_blocks([(b0[0], same_pt, b0[2], b0[3], b0[4])] + blocks[1:], g, u))
    neg_count += 1

    # 3. Count- and degree-preserving teammate-pair trades (15 cases)
    # Swap p1 in B1 (grp r1) with p2 in B2 (grp r2) where B1 already has a point in grp r2
    # and B2 already has a point in grp r1. Preserves block count, distinctness, and exact degree 301!
    teammate_trades = 0
    seen_pairs_idx: set[tuple[int, int]] = set()
    block_set = set(blocks)
    while teammate_trades < 15:
        i = rng.randrange(len(blocks))
        j = rng.randrange(len(blocks))
        if i == j or (min(i, j), max(i, j)) in seen_pairs_idx:
            continue
        B1, B2 = blocks[i], blocks[j]
        if set(B1) & set(B2):
            continue
        g1 = {p % u: p for p in B1}
        g2 = {p % u: p for p in B2}
        common_g = sorted(set(g1) & set(g2))
        if len(common_g) < 2:
            continue
        r1, r2 = common_g[0], common_g[1]
        p1, p2 = g1[r1], g2[r2]
        n1 = tuple(sorted(p2 if x == p1 else x for x in B1))
        n2 = tuple(sorted(p1 if x == p2 else x for x in B2))
        if n1 == n2 or n1 in block_set or n2 in block_set:
            continue
        seen_pairs_idx.add((min(i, j), max(i, j)))
        mut = list(blocks)
        mut[i], mut[j] = n1, n2
        must_reject(f"teammate_trade_{teammate_trades}", lambda m=mut: verify_blocks(m, g, u))
        teammate_trades += 1
        neg_count += 1

    # 4. Count-, degree-, AND team-distinctness-preserving 2-block cross trades (15 cases)
    # Swap p1 in B1 and p2 in B2 from the SAME group r (p1 != p2).
    # Every block still has 5 distinct groups, every point still has degree 301, all blocks distinct!
    cross_trades = 0
    while cross_trades < 15:
        i = rng.randrange(len(blocks))
        j = rng.randrange(len(blocks))
        if i == j or (min(i, j), max(i, j)) in seen_pairs_idx:
            continue
        B1, B2 = blocks[i], blocks[j]
        if set(B1) & set(B2):
            continue
        g1 = {p % u: p for p in B1}
        g2 = {p % u: p for p in B2}
        common_g = sorted(set(g1) & set(g2))
        if not common_g:
            continue
        r = common_g[0]
        p1, p2 = g1[r], g2[r]
        n1 = tuple(sorted(p2 if x == p1 else x for x in B1))
        n2 = tuple(sorted(p1 if x == p2 else x for x in B2))
        if n1 == n2 or n1 in block_set or n2 in block_set:
            continue
        seen_pairs_idx.add((min(i, j), max(i, j)))
        mut = list(blocks)
        mut[i], mut[j] = n1, n2
        # Verify on raw bytes too for the first 3 so serialized path is exercised
        if cross_trades < 3:
            mut_raw = serialize_blocks(mut)
            must_reject(f"cross_trade_bytes_{cross_trades}", lambda b=mut_raw: audit_bytes(b, g, u))
        else:
            must_reject(f"cross_trade_{cross_trades}", lambda m=mut: verify_blocks(m, g, u))
        cross_trades += 1
        neg_count += 1

    # 5. Count-, degree-, AND team-distinctness-preserving 3-block cyclic trades (5 cases)
    cyclic_trades = 0
    while cyclic_trades < 5:
        r = cyclic_trades % u
        idxs = []
        pts = set()
        tries = 0
        while len(idxs) < 3 and tries < 200:
            tries += 1
            k = rng.randrange(len(blocks))
            if k in idxs:
                continue
            blk = blocks[k]
            hits = [p for p in blk if p % u == r]
            if not hits or hits[0] in pts:
                continue
            if any(set(blk) & set(blocks[prev_i]) for prev_i in idxs):
                continue
            idxs.append(k)
            pts.add(hits[0])
        if len(idxs) < 3:
            continue
        i0, i1, i2 = idxs
        p0 = [p for p in blocks[i0] if p % u == r][0]
        p1 = [p for p in blocks[i1] if p % u == r][0]
        p2 = [p for p in blocks[i2] if p % u == r][0]
        n0 = tuple(sorted(p1 if x == p0 else x for x in blocks[i0]))
        n1 = tuple(sorted(p2 if x == p1 else x for x in blocks[i1]))
        n2 = tuple(sorted(p0 if x == p2 else x for x in blocks[i2]))
        if len({n0, n1, n2}) < 3 or any(n in block_set for n in (n0, n1, n2)):
            continue
        mut = list(blocks)
        mut[i0], mut[i1], mut[i2] = n0, n1, n2
        must_reject(f"cyclic3_trade_{cyclic_trades}", lambda m=mut: verify_blocks(m, g, u))
        cyclic_trades += 1
        neg_count += 1

    # 6. Positive tests: 2 valid relabellings preserving groups-by-mod-15
    pos_count = 0
    for trial in range(2):
        grp_perm = list(range(u))
        rng.shuffle(grp_perm)
        within_perms = [list(range(g)) for _ in range(u)]
        for wp in within_perms:
            rng.shuffle(wp)
        mapping = [u * within_perms[x % u][x // u] + grp_perm[x % u] for x in range(v)]
        relabelled = [tuple(sorted(mapping[p] for p in blk)) for blk in blocks]
        relabelled_raw = serialize_blocks(relabelled)
        res = audit_bytes(relabelled_raw, g, u)
        assert res["blocks"] == len(blocks)
        assert res["cross_pairs_once"] == (u * (u - 1) * g * g) // 2
        assert res["same_pairs_absent"] == (u * g * (g - 1)) // 2
        pos_count += 1

    return {
        "negative_rejected": neg_count,
        "format_corruptions": len(format_cases),
        "structural_corruptions": 6,
        "teammate_trades": teammate_trades,
        "cross_trades": cross_trades,
        "cyclic3_trades": cyclic_trades,
        "positive_relabellings": pos_count,
    }


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("usage: audit86.py <blocks_file> [g=86] [--selftest]", file=sys.stderr)
        return 2
    path = Path(argv[1])
    g = 86
    do_selftest = False
    for arg in argv[2:]:
        if arg == "--selftest":
            do_selftest = True
        else:
            g = int(arg)

    raw = path.read_bytes()
    stats = audit_bytes(raw, g)
    print(f"PASS {path.name}")
    for k, val in stats.items():
        print(f"  {k}: {val}")

    if do_selftest:
        st = run_selftest(raw, g)
        print("SELFTEST PASS")
        for k, val in st.items():
            print(f"  {k}: {val}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
