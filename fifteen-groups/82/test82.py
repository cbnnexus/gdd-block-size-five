#!/usr/bin/env python3
"""Standalone exhaustive verifier and adversarial self-test for 5-GDD(82^15).

Python 3.10+, standard library only.
"""

from __future__ import annotations

from array import array
from hashlib import sha256
from pathlib import Path
import random
import re
import sys

HOME = Path(__file__).resolve().parent
G = 82
U = 15
V = G * U  # 1230
EXPECTED_BLOCKS = 70602
EXPECTED_DEGREE = 287
EXPECTED_CROSS = 706020
EXPECTED_SAME = 49815
DIGEST = "0475f7714aa24e4c2ac7a1b50ecd5a4789748f175d9ff8962caf7c1545852090"


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def parse_strict(data: bytes) -> list[tuple[int, int, int, int, int]]:
    require(b"\r" not in data, "crlf")
    require(data.endswith(b"\n") and data.count(b"\n") == EXPECTED_BLOCKS, "length")
    pat = re.compile(rb"(?:0|[1-9][0-9]{0,3})(?: (?:0|[1-9][0-9]{0,3})){4}")
    blocks: list[tuple[int, int, int, int, int]] = []
    prev: tuple[int, int, int, int, int] | None = None
    for line in data[:-1].split(b"\n"):
        require(pat.fullmatch(line) is not None, "format")
        blk = tuple(int(t) for t in line.split())
        require(blk[0] < blk[1] < blk[2] < blk[3] < blk[4], "order_in_block")
        require(0 <= blk[0] and blk[4] < V, "range")
        if prev is not None:
            require(prev < blk, "order_lines")
        prev = blk
        blocks.append(blk)  # type: ignore[arg-type]
    return blocks


def verify_all_pairs(blocks: list[tuple[int, ...]]) -> tuple[int, int, int]:
    require(len(blocks) == EXPECTED_BLOCKS, "size")
    counts = array("I", [0]) * (V * V)
    deg = [0] * V
    seen: set[tuple[int, ...]] = set()
    for b in blocks:
        require(len(b) == 5 and all(type(x) is int and 0 <= x < V for x in b), "point")
        canon = tuple(sorted(b))
        require(len(set(canon)) == 5, "dup_point")
        require(len({x % U for x in canon}) == 5, "teams")
        require(canon not in seen, "duplicate")
        seen.add(canon)
        for i in range(5):
            a = canon[i]
            deg[a] += 1
            for j in range(i + 1, 5):
                c = canon[j]
                counts[a * V + c] += 1
                counts[c * V + a] += 1
    require(all(d == EXPECTED_DEGREE for d in deg), "degrees")
    cross = same = 0
    for a in range(V):
        ta = a % U
        row = a * V
        for b in range(a + 1, V):
            c = counts[row + b]
            if ta == b % U:
                require(c == 0, f"pair teammate ({a},{b}) count={c}")
                same += 1
            else:
                require(c == 1, f"pair cross ({a},{b}) count={c}")
                cross += 1
    require((cross, same) == (EXPECTED_CROSS, EXPECTED_SAME), "totals")
    return len(blocks), cross, same


def run_tests(raw: bytes, blocks: list[tuple[int, int, int, int, int]]) -> None:
    def expect_reject(fn, prefix: str) -> None:
        try:
            fn()
        except ValueError as exc:
            if str(exc).startswith(prefix):
                return
            raise AssertionError(f"Expected {prefix!r}, got {str(exc)!r}") from exc
        raise AssertionError(f"Unexpectedly accepted {prefix!r}")

    # Format corruptions
    expect_reject(lambda: parse_strict(raw.replace(b"\n", b"\r\n", 1)), "crlf")
    expect_reject(lambda: parse_strict(raw[:-1]), "length")
    expect_reject(lambda: parse_strict(raw + b"\n"), "length")
    expect_reject(lambda: parse_strict(b"00" + raw[1:]), "format")
    expect_reject(lambda: parse_strict(raw.replace(b" ", b"\t", 1)), "format")
    lines = raw.split(b"\n")[:-1]
    expect_reject(lambda: parse_strict(b"\n".join([lines[1], lines[0]] + lines[2:]) + b"\n"), "order_lines")

    # Structural corruptions
    expect_reject(lambda: verify_all_pairs(blocks[:-1]), "size")
    expect_reject(lambda: verify_all_pairs([blocks[1]] + blocks[1:]), "duplicate")
    expect_reject(lambda: verify_all_pairs([(0, 1, 2, 3, 15)] + blocks[1:]), "teams")
    expect_reject(lambda: verify_all_pairs([(0, 1, 2, 3, V)] + blocks[1:]), "point")
    expect_reject(lambda: verify_all_pairs([(0, 1, 2, 3, -1)] + blocks[1:]), "point")

    # 10 degree- and team-preserving teammate trades
    rng = random.Random(8215)
    bset = set(blocks)
    trades = 0
    for _ in range(500):
        if trades >= 10:
            break
        i, j = rng.sample(range(len(blocks)), 2)
        bi, bj = blocks[i], blocks[j]
        ti = {x % U: x for x in bi}
        tj = {x % U: x for x in bj}
        common = [t for t in ti if t in tj and ti[t] != tj[t]]
        if not common:
            continue
        t = rng.choice(common)
        pi, pj = ti[t], tj[t]
        nbi = tuple(sorted(pj if x == pi else x for x in bi))
        nbj = tuple(sorted(pi if x == pj else x for x in bj))
        if nbi == nbj or nbi in bset or nbj in bset:
            continue
        damaged = list(blocks)
        damaged[i] = nbi  # type: ignore[assignment]
        damaged[j] = nbj  # type: ignore[assignment]
        expect_reject(lambda m=damaged: verify_all_pairs(m), "pair ")
        trades += 1
    assert trades == 10

    # Valid relabelling must pass
    shift = 17
    relabelled = [tuple(sorted((x + shift) % V for x in b)) for b in reversed(blocks)]
    verify_all_pairs(relabelled)
    print(f"21 corruptions rejected (incl. {trades} degree/team-preserving trades) and relabelled schedule accepted")


if __name__ == "__main__":
    target = Path(sys.argv[1]) if sys.argv[1:] else HOME / "blocks_82_15.txt"
    raw = target.read_bytes()
    blocks = parse_strict(raw)
    res = verify_all_pairs(blocks)
    digest = sha256(raw).hexdigest()
    print("blocks, cross once, teammate absent:", res)
    print("sha256:", digest)
    if not sys.argv[1:]:
        require(digest == DIGEST, "digest")
        run_tests(raw, blocks)
