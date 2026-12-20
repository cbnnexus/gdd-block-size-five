"""Independent exact verifier for an index-one 5-GDD of type g^15 (default g=14).

Written strictly from the mathematical definition before reading any finder code.
Checks strict canonical byte formatting, block uniqueness, team distinctness,
uniform point degree, and every one of the binom(15g, 2) unordered pairs directly
in an explicit flat pair table with zero symmetry assumptions.
"""

from __future__ import annotations

import hashlib
import random
import re
import sys
from pathlib import Path

U = 15
K = 5
LINE_RE = re.compile(rb"^(?:0|[1-9][0-9]*)(?: (?:0|[1-9][0-9]*)){4}$")


def parse_strict_bytes(raw: bytes, v: int) -> list[tuple[int, int, int, int, int]]:
    if not raw:
        raise ValueError("empty file")
    if b"\r" in raw:
        raise ValueError("CR byte forbidden")
    if not raw.endswith(b"\n"):
        raise ValueError("missing trailing LF")
    lines = raw[:-1].split(b"\n")
    blocks: list[tuple[int, int, int, int, int]] = []
    prev: tuple[int, int, int, int, int] | None = None
    for idx, line in enumerate(lines, start=1):
        if not LINE_RE.match(line):
            raise ValueError(f"malformed line {idx}: {line!r}")
        nums = tuple(int(tok) for tok in line.split(b" "))
        if len(nums) != K:
            raise ValueError(f"line {idx}: wrong length {len(nums)}")
        if nums[0] < 0 or nums[-1] >= v:
            raise ValueError(f"line {idx}: point out of range 0..{v - 1}: {nums}")
        for i in range(1, K):
            if nums[i - 1] >= nums[i]:
                raise ValueError(f"line {idx}: block not strictly increasing: {nums}")
        if prev is not None:
            if nums == prev:
                raise ValueError(f"line {idx}: duplicate block {nums}")
            if nums < prev:
                raise ValueError(f"line {idx}: blocks not strictly sorted at {nums}")
        prev = nums
        blocks.append(nums)
    return blocks


def verify_blocks_direct(blocks: list[tuple[int, int, int, int, int]], g: int) -> dict[str, int]:
    if g <= 0 or g % 2 != 0:
        raise ValueError(f"g must be positive even integer, got {g}")
    v = U * g
    expected_blocks = (21 * g * g) // 2
    expected_degree = (7 * g) // 2
    expected_cross = 105 * g * g
    expected_same = U * g * (g - 1) // 2
    expected_total = v * (v - 1) // 2

    if len(blocks) != expected_blocks:
        raise ValueError(f"wrong block count: got {len(blocks)}, expected {expected_blocks}")

    seen = set()
    degrees = [0] * v
    pair_counts = [0] * (v * v)

    for idx, blk in enumerate(blocks):
        if len(blk) != K:
            raise ValueError(f"block {idx}: wrong size {len(blk)}")
        for i in range(K):
            if not (0 <= blk[i] < v):
                raise ValueError(f"block {idx}: out of range {blk}")
            if i > 0 and blk[i - 1] >= blk[i]:
                raise ValueError(f"block {idx}: not strictly increasing {blk}")
        if blk in seen:
            raise ValueError(f"duplicate block {blk}")
        seen.add(blk)

        teams = set()
        for p in blk:
            t = p % U
            if t in teams:
                raise ValueError(f"block {idx} {blk}: repeated team {t}")
            teams.add(t)
            degrees[p] += 1

        for i in range(K):
            a = blk[i]
            row = a * v
            for j in range(i + 1, K):
                pair_counts[row + blk[j]] += 1

    for p, d in enumerate(degrees):
        if d != expected_degree:
            raise ValueError(f"point {p}: degree {d}, expected {expected_degree}")

    cross_once = 0
    same_zero = 0
    for a in range(v):
        row = a * v
        ta = a % U
        for b in range(a + 1, v):
            c = pair_counts[row + b]
            if ta == b % U:
                if c != 0:
                    raise ValueError(f"teammate pair ({a},{b}) covered {c} times")
                same_zero += 1
            else:
                if c != 1:
                    raise ValueError(f"cross-team pair ({a},{b}) covered {c} times")
                cross_once += 1

    if cross_once != expected_cross or same_zero != expected_same or (cross_once + same_zero) != expected_total:
        raise ValueError("pair totals mismatch")

    return {
        "g": g,
        "v": v,
        "blocks": len(blocks),
        "degree": expected_degree,
        "total_pairs": expected_total,
        "cross_pairs_once": cross_once,
        "same_pairs_zero": same_zero,
    }


def verify_raw(raw: bytes, g: int) -> dict[str, int]:
    blocks = parse_strict_bytes(raw, U * g)
    return verify_blocks_direct(blocks, g)


def serialize_canonical(blocks: list[tuple[int, int, int, int, int]]) -> bytes:
    canon = sorted(tuple(sorted(b)) for b in blocks)
    return ("\n".join(" ".join(str(x) for x in b) for b in canon) + "\n").encode("ascii")


def run_self_tests(raw: bytes, blocks: list[tuple[int, int, int, int, int]], g: int) -> None:
    v = U * g
    neg_count = 0
    pos_count = 0

    def must_fail_raw(label: str, data: bytes) -> None:
        nonlocal neg_count
        try:
            verify_raw(data, g)
        except ValueError:
            neg_count += 1
            return
        raise AssertionError(f"accepted malformed/invalid raw case: {label}")

    def must_fail_blocks(label: str, blks: list[tuple[int, int, int, int, int]]) -> None:
        nonlocal neg_count
        try:
            verify_blocks_direct(blks, g)
        except ValueError:
            neg_count += 1
            return
        raise AssertionError(f"accepted invalid block case: {label}")

    nl = raw.index(b"\n")
    nl2 = raw.index(b"\n", nl + 1)
    first_line = raw[:nl]
    second_line = raw[nl + 1 : nl2]

    # 1. Format and parsing corruptions (16 cases)
    must_fail_raw("empty", b"")
    must_fail_raw("no_trailing_lf", raw[:-1])
    must_fail_raw("crlf", raw.replace(b"\n", b"\r\n", 1))
    must_fail_raw("trailing_blank_line", raw + b"\n")
    must_fail_raw("leading_blank_line", b"\n" + raw)
    must_fail_raw("leading_space", b" " + raw)
    must_fail_raw("trailing_space", first_line + b" \n" + raw[nl + 1 :])
    must_fail_raw("double_space", first_line.replace(b" ", b"  ", 1) + raw[nl:])
    must_fail_raw("tab_sep", first_line.replace(b" ", b"\t", 1) + raw[nl:])
    must_fail_raw("leading_zero", b"0" + raw)
    must_fail_raw("negative_num", b"-" + raw)
    must_fail_raw("non_ascii", b"\xff" + raw[1:])
    must_fail_raw("arity_4", b" ".join(first_line.split(b" ")[:-1]) + raw[nl:])
    must_fail_raw("arity_6", first_line + f" {v - 1}".encode("ascii") + raw[nl:])
    must_fail_raw("out_of_range", b" ".join(first_line.split(b" ")[:-1] + [str(v).encode("ascii")]) + raw[nl:])
    toks = first_line.split(b" ")
    must_fail_raw("unsorted_within_line", b" ".join([toks[1], toks[0], toks[2], toks[3], toks[4]]) + raw[nl:])
    must_fail_raw("unsorted_lines", second_line + b"\n" + first_line + b"\n" + raw[nl2 + 1 :])

    # 2. Structural / count corruptions (6 cases)
    must_fail_blocks("missing_first", blocks[1:])
    must_fail_blocks("missing_last", blocks[:-1])
    must_fail_blocks("extra_dup", blocks + [blocks[0]])
    dup_replace = list(blocks)
    dup_replace[7] = blocks[0]
    must_fail_blocks("count_preserving_dup", dup_replace)
    shifted = list(blocks)
    b0 = list(shifted[0])
    b0[0] = (b0[0] + U) % v
    shifted[0] = tuple(sorted(b0))
    must_fail_blocks("single_point_same_team_shift", shifted)
    # Swap two points across two blocks that share a teammate -> duplicate within block
    must_fail_blocks(
        "duplicate_point_inside_block",
        [(blocks[0][0], blocks[0][0], blocks[0][2], blocks[0][3], blocks[0][4])] + blocks[1:],
    )

    # 3. 20 team-preserving AND degree-preserving cross-pair trades (every count & team rule holds, pairs break)
    tp_trades = 0
    for i in range(len(blocks)):
        if tp_trades >= 20:
            break
        x = blocks[i][0]
        tx = x % U
        for j in range(i + 1, len(blocks)):
            pos_y = next((idx for idx, p in enumerate(blocks[j]) if p % U == tx and p != x), None)
            if pos_y is None:
                continue
            mut = list(blocks)
            bi = list(mut[i])
            bj = list(mut[j])
            bi[0], bj[pos_y] = bj[pos_y], bi[0]
            mut[i] = tuple(sorted(bi))
            mut[j] = tuple(sorted(bj))
            if mut[i] == mut[j]:
                continue
            must_fail_blocks(f"team_deg_preserving_trade_{tp_trades}", mut)
            tp_trades += 1
            break
    assert tp_trades == 20

    # 4. 20 teammate-creating AND degree-preserving trades
    tm_trades = 0
    for i in range(len(blocks)):
        if tm_trades >= 20:
            break
        x = blocks[i][0]
        t_target = blocks[i][1] % U
        for j in range(i + 1, len(blocks)):
            pos_y = next(
                (
                    idx
                    for idx, p in enumerate(blocks[j])
                    if p % U == t_target and p not in blocks[i] and x not in blocks[j]
                ),
                None,
            )
            if pos_y is None:
                continue
            mut = list(blocks)
            bi = list(mut[i])
            bj = list(mut[j])
            bi[0], bj[pos_y] = bj[pos_y], bi[0]
            mut[i] = tuple(sorted(bi))
            mut[j] = tuple(sorted(bj))
            must_fail_blocks(f"teammate_deg_preserving_trade_{tm_trades}", mut)
            tm_trades += 1
            break
    assert tm_trades == 20

    # 5. Positive invariance tests: 5 random group-preserving relabellings MUST PASS
    rng = random.Random(20261219)
    for trial in range(5):
        team_perm = list(range(U))
        rng.shuffle(team_perm)
        pt_map = [0] * v
        for t in range(U):
            members = list(range(g))
            rng.shuffle(members)
            for r, mr in enumerate(members):
                pt_map[t + U * r] = team_perm[t] + U * mr
        relabeled = [tuple(pt_map[p] for p in blk) for blk in blocks]
        canon_bytes = serialize_canonical(relabeled)
        verify_raw(canon_bytes, g)
        pos_count += 1

    print(
        f"SELF-TESTS PASSED: rejected={neg_count} "
        f"(17 format, 6 structural/count, {tp_trades} team+deg trades, {tm_trades} teammate+deg trades), "
        f"accepted_relabellings={pos_count}"
    )


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("Usage: python audit14.py <blocks_file> [g=14] [--self-test]", file=sys.stderr)
        return 2
    path = Path(argv[1])
    g = 14
    self_test = False
    for arg in argv[2:]:
        if arg == "--self-test":
            self_test = True
        else:
            g = int(arg)

    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    blocks = parse_strict_bytes(raw, U * g)
    stats = verify_blocks_direct(blocks, g)

    print(f"PASS: 5-GDD of type {g}^15")
    print(f"  file: {path}")
    print(f"  bytes: {len(raw)}")
    print(f"  sha256: {digest}")
    print(f"  points: {stats['v']} (15 teams of {g} by mod 15)")
    print(f"  blocks: {stats['blocks']} (degree {stats['degree']} at every point)")
    print(
        f"  pairs: {stats['total_pairs']} total = "
        f"{stats['cross_pairs_once']} cross-team (each 1x) + "
        f"{stats['same_pairs_zero']} within-team (each 0x)"
    )

    if self_test:
        run_self_tests(raw, blocks, g)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
