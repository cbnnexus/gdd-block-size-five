"""Strict whole-design check, independent of the generation rule. Python 3.9+."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys


def team(x):
    return 64 if x >= 192 else 32 * (x // 96) + x % 32


def check(data):
    lines = data.replace(b"\r\n", b"\n").removesuffix(b"\n").split(b"\n")
    if len(lines) != 1872:
        raise ValueError(f"Expected 1872 lines, got {len(lines)}")
    blocks = set()
    visits = Counter()
    pairs = Counter()
    for i, line in enumerate(lines, 1):
        if not re.fullmatch(rb"(?:0|[1-9][0-9]{0,2})(?: (?:0|[1-9][0-9]{0,2})){4}", line):
            raise ValueError(f"Invalid format at line {i}")
        b = tuple(sorted(map(int, line.split())))
        if b[-1] >= 195 or len(set(b)) != 5:
            raise ValueError(f"Invalid point set at line {i}")
        if b in blocks:
            raise ValueError(f"Duplicate block at line {i}")
        blocks.add(b)
        visits.update(b)
        pairs.update(combinations(b, 2))
    missing = repeated = forbidden = excess = 0
    for a, b in combinations(range(195), 2):
        n = pairs[a, b]
        if team(a) == team(b):
            forbidden += n
        else:
            missing += n == 0
            repeated += n > 1
            excess += max(0, n - 1)
    bad_counts = sum(visits[x] != 48 for x in range(195))
    if missing or repeated or forbidden or bad_counts:
        raise ValueError(f"{missing=} {repeated=} {excess=} {forbidden=} {bad_counts=}")
    return (f"{len(blocks)} distinct blocks. 195 points with 48 visits each. "
            f"18915 pairs checked, {len(pairs)} cross-team pairs once, "
            f"195 within-team pairs absent. {missing=} {repeated=} {forbidden=}")


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("blocks.txt")
    print(check(source.read_bytes()))
