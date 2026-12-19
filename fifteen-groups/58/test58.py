"""Standalone exhaustive verification of a 5-GDD of type 58^15. Python 3.10+."""
import re
import sys
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

HOME = Path(__file__).resolve().parent
N = 870
DIGEST = "34dfeba7fd6ecc1718f7bfdd22f699882129974d1015f5fe9e7ca6c7c1c8360a"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parse(data):
    require(data.endswith(b"\n") and data.count(b"\n") == 35322, "length")
    fmt = re.compile(rb"(?:0|[1-9][0-9]{0,3})(?: (?:0|[1-9][0-9]{0,3})){4}")
    for line in data[:-1].split(b"\n"):
        require(fmt.fullmatch(line), "format")
        yield tuple(map(int, line.split()))


def check(blocks):
    points = range(N)
    require(Counter(x % 15 for x in points) == dict.fromkeys(range(15), 58), "partition")
    # For each person count every encounter with every partner. No orbit assumptions.
    visits = [[] for _ in points]
    seen = set()
    for row in blocks:
        require(len(row) == 5 and all(type(x) is int and x in points for x in row), "point")
        require(len({x % 15 for x in row}) == 5, "teams")
        key = frozenset(row)
        require(key not in seen, "duplicate")
        seen.add(key)
        for x in row:
            visits[x].append(row)
    require(len(seen) == 35322, "size")
    require(all(len(v) == 203 for v in visits), "degrees")
    cross = within = 0
    for x, rows in enumerate(visits):
        counts = Counter(y for row in rows for y in row if y != x)
        for y in range(x):
            want = int((x - y) % 15 != 0)
            if counts[y] != want:
                raise ValueError(f"pair {y},{x} occurs {counts[y]} times, expected {want}")
            cross += want
            within += 1 - want
    require((cross, within) == (353220, 24795), "pair totals")
    return len(seen), cross, within


def tests(data, rows):
    def reject(fn, category):
        try:
            fn()
        except ValueError as exc:
            if str(exc).startswith(category):
                return
            raise
        raise RuntimeError("accepted " + category)

    for bad in [data[:-1], data[16:], data + b"\n", b"-" + data, b"00" + data,
                b"1 " + data, data.replace(b" ", b"\t", 1)]:
        reject(lambda: list(parse(bad)), "length" if bad.count(b"\n") != 35322 or
               not bad.endswith(b"\n") else "format")
    for row, category in [(rows[1], "duplicate"), ((0, 1, 2, 3, 15), "teams"),
                          ((0, 1, 2, 3, N), "point"), ((0, 1, 2, 3, -1), "point")]:
        reject(lambda: check([row] + rows[1:]), category)
    reject(lambda: check(rows[:-1]), "size")
    # Exchange two people from one team, preserving degrees and every block's team set.
    for team in (0, 7, 14):
        a, b = team, team + 15
        i, j = [next(k for k, r in enumerate(rows) if x in r) for x in (a, b)]
        damaged = rows.copy()
        for k in (i, j):
            damaged[k] = tuple({a: b, b: a}.get(x, x) for x in rows[k])
        reject(lambda: check(damaged), "pair ")
    check(tuple((x + 1) % N for x in r) for r in reversed(rows))
    print("15 corruptions rejected and relabelled schedule accepted")


if __name__ == "__main__":
    raw = (Path(sys.argv[1]) if sys.argv[1:] else HOME / "blocks_58_15.txt").read_bytes()
    rows = list(parse(raw))
    print("blocks, cross once, within absent", check(rows))
    print(sha256(raw).hexdigest())
    if not sys.argv[1:]:
        require(sha256(raw).hexdigest() == DIGEST, "digest")
        tests(raw, rows)
