#!/usr/bin/env python3
"""Standalone exhaustive verifier + adversarial self-test for 5-GDD(38^15)."""

from __future__ import annotations

import hashlib
import random
import sys
from pathlib import Path

G = 38
U = 15
V = G * U  # 570
EXPECTED_BLOCKS = U * (U - 1) * G * G // 20  # 15,162
EXPECTED_DEGREE = (U - 1) * G // 4  # 133


def parse_strict(raw: bytes) -> list[tuple[int, int, int, int, int]]:
    if b"\r" in raw:
        raise ValueError("CR byte found; expected LF-only ASCII")
    if not raw.endswith(b"\n"):
        raise ValueError("missing trailing LF")
    text = raw.decode("ascii")
    lines = text[:-1].split("\n")
    blocks: list[tuple[int, int, int, int, int]] = []
    prev: tuple[int, ...] | None = None
    for idx, ln in enumerate(lines, 1):
        parts = ln.split(" ")
        if len(parts) != 5 or any(not p.isdigit() or (len(p) > 1 and p[0] == "0") for p in parts):
            raise ValueError(f"malformed block on line {idx}: {ln!r}")
        blk = tuple(int(p) for p in parts)
        if not (0 <= blk[0] < blk[1] < blk[2] < blk[3] < blk[4] < V):
            raise ValueError(f"out-of-range or unsorted block on line {idx}: {blk}")
        if prev is not None and blk <= prev:
            raise ValueError(f"file not strictly sorted at line {idx}: {blk} <= {prev}")
        prev = blk
        blocks.append(blk)
    return blocks


def verify_all_pairs(blocks: list[tuple[int, int, int, int, int]]) -> dict[str, int]:
    if len(blocks) != EXPECTED_BLOCKS:
        raise ValueError(f"expected {EXPECTED_BLOCKS} blocks, got {len(blocks)}")
    seen_blocks: set[tuple[int, int, int, int, int]] = set()
    deg = [0] * V
    pair_cnt = bytearray(V * V)
    for idx, blk in enumerate(blocks):
        if len(blk) != 5 or len(set(blk)) != 5:
            raise ValueError(f"bad block cardinality at {idx}: {blk}")
        if blk in seen_blocks:
            raise ValueError(f"duplicate block at {idx}: {blk}")
        seen_blocks.add(blk)
        for i in range(5):
            a = blk[i]
            if not (0 <= a < V):
                raise ValueError(f"point out of range: {a}")
            deg[a] += 1
            for j in range(i + 1, 5):
                b = blk[j]
                if a % U == b % U:
                    raise ValueError(f"same-group pair ({a}, {b}) in block {blk}")
                x, y = (a, b) if a < b else (b, a)
                k = x * V + y
                if pair_cnt[k] != 0:
                    raise ValueError(f"repeated cross-group pair ({x}, {y}) in block {blk}")
                pair_cnt[k] = 1
    bad_deg = [p for p, d in enumerate(deg) if d != EXPECTED_DEGREE]
    if bad_deg:
        raise ValueError(f"{len(bad_deg)} points have wrong degree (first: pt={bad_deg[0]} deg={deg[bad_deg[0]]})")
    cross_ok = 0
    same_zero = 0
    for x in range(V):
        base = x * V
        gx = x % U
        for y in range(x + 1, V):
            c = pair_cnt[base + y]
            if gx == y % U:
                if c != 0:
                    raise ValueError(f"same-group pair ({x}, {y}) covered {c} times")
                same_zero += 1
            else:
                if c != 1:
                    raise ValueError(f"cross-group pair ({x}, {y}) covered {c} times")
                cross_ok += 1
    return {
        "v": V,
        "blocks": len(blocks),
        "degree": EXPECTED_DEGREE,
        "total_pairs": V * (V - 1) // 2,
        "cross_pairs_once": cross_ok,
        "same_pairs_absent": same_zero,
    }


def run_selftest(blocks: list[tuple[int, int, int, int, int]]) -> int:
    rng = random.Random(3815)
    rejected = 0

    def must_reject(mut: list[tuple[int, int, int, int, int]], label: str) -> None:
        nonlocal rejected
        try:
            verify_all_pairs(mut)
        except ValueError:
            rejected += 1
            return
        raise AssertionError(f"checker failed to reject corruption: {label}")

    # 1. Missing block & duplicate block
    must_reject(blocks[:-1], "drop_last_block")
    must_reject(blocks[:-1] + [blocks[0]], "dup_block")

    # 2. Team-preserving 2-block cross trades (preserve block count, teams, AND every point's degree!)
    for t in range(10):
        i = rng.randrange(len(blocks))
        b1 = blocks[i]
        g1 = {x % U: x for x in b1}
        for _ in range(500):
            j = rng.randrange(len(blocks))
            if j == i:
                continue
            b2 = blocks[j]
            common = [x % U for x in b2 if (x % U) in g1 and x != g1[x % U]]
            if common:
                tg = common[0]
                x1 = g1[tg]
                x2 = next(x for x in b2 if x % U == tg)
                nb1 = tuple(sorted(x2 if x == x1 else x for x in b1))
                nb2 = tuple(sorted(x1 if x == x2 else x for x in b2))
                mut = list(blocks)
                mut[i] = nb1
                mut[j] = nb2
                must_reject(mut, f"team_degree_preserving_trade_{t}")
                break

    # 3. Teammate replacement (breaks pairs, preserves teams)
    for t in range(5):
        i = rng.randrange(len(blocks))
        b = list(blocks[i])
        b[0] = (b[0] + U) % V
        mut = list(blocks)
        mut[i] = tuple(sorted(b))
        must_reject(mut, f"teammate_shift_{t}")

    # 4. Valid mod-15-preserving relabelling MUST PASS
    gperm = list(range(U))
    rng.shuffle(gperm)
    row_perms = []
    for _ in range(U):
        rp = list(range(G))
        rng.shuffle(rp)
        row_perms.append(rp)
    relabelled = sorted(
        tuple(sorted(U * row_perms[x % U][x // U] + gperm[x % U] for x in b))
        for b in blocks
    )
    verify_all_pairs(relabelled)
    return rejected


def main(argv: list[str]) -> int:
    path = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent / "blocks_38_15.txt"
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    blocks = parse_strict(raw)
    stats = verify_all_pairs(blocks)
    rej = run_selftest(blocks)
    print(f"PASS {path.name}: sha256={sha} {stats} selftest_rejected={rej} valid_relabel=PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
