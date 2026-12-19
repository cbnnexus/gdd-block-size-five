"""Independent finite check for 18^15. Run python -I audit18.py (Python >=3.10)."""
import json
import re
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
HASH = "e859faaeff269a16f0838e05feb5149149d96f1a269b317a848fc16802c294a5"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique_keys(pairs):
    require(len(dict(pairs)) == len(pairs), "duplicate key")
    return dict(pairs)


def regenerate(data):
    r = json.loads(data, object_pairs_hook=unique_keys)
    for key, expected in dict(g=18, N=270, full_orbit_len=135, short_orbit_len=27,
                              groups="x mod 15", map="x -> x + 2j mod N").items():
        require(type(r[key]) is type(expected) and r[key] == expected, key)
    full, short = r["base_blocks"], r["short_blocks"]
    require(len(full) == 25 and short == [[0,54,108,162,216]], "starters")
    rows = []
    for period, seeds in [(135, full), (27, short)]:
        for b in seeds:
            require(type(b) is list and len(b) == 5 and
                    all(type(x) is int and 0 <= x < 270 for x in b), "bad starter")
            for shift in range(0, 2 * period, 2):
                rows.append(tuple(sorted((x + shift) % 270 for x in b)))
    return sorted(rows)


def parse(data):
    lines = data.split(b"\n")
    require(lines.pop() == b"", "expected final LF")
    require(all(re.fullmatch(rb"[0-9]+( [0-9]+){4}", line) for line in lines), "syntax")
    return [tuple(map(int, line.split())) for line in lines]


def check(rows):
    # Column x of the block-by-point incidence matrix as an integer.
    require(len(rows) == 3402, "length")
    columns = [0] * 270
    seen = set()
    for i, row in enumerate(rows):
        require(len(row) == 5 and all(type(x) is int and 0 <= x < 270 for x in row), "point")
        require(len({x % 15 for x in row}) == 5, "teams")
        key = frozenset(row)
        require(key not in seen, "duplicate")
        seen.add(key)
        for x in row:
            columns[x] |= 1 << i
    require(all(c.bit_count() == 63 for c in columns), "replication")
    cross = inside = 0
    for x, y in combinations(range(270), 2):
        multiplicity = (columns[x] & columns[y]).bit_count()
        if x % 15 != y % 15:
            require(multiplicity == 1, f"pair {x},{y} occurs {multiplicity} times")
            cross += 1
        else:
            require(multiplicity == 0, "teammates")
            inside += 1
    require((cross, inside) == (34020, 2295), "pair counts")
    return len(seen), cross, inside


def test(rows):
    def rejects(fn, arg, reason):
        try:
            fn(arg)
        except ValueError as e:
            require(str(e).startswith(reason), str(e))
            return
        raise RuntimeError(f"missed {reason}")
    rejects(parse, b"0 1 2 3 4e0\n", "syntax")
    rejects(parse, b"0 1 2 3 4", "expected")
    rejects(check, rows[:-1], "length")
    for bad, reason in [((0,1,2,3), "point"), ((0,1,2,3,270), "point"),
                        ((0,1,2,3,False), "point"), ((0,1,2,3,15), "teams"),
                        ((0,1,2,3,3), "teams"), (rows[1][::-1], "duplicate")]:
        rejects(check, [bad] + rows[1:], reason)
    # Trade two points of team 0 between two blocks. Even the team of
    # each slot and every individual replication count are unchanged.
    for x in (15, 30):
        tampered = rows.copy()
        i = next(i for i,b in enumerate(rows) if x in b)
        tampered[0] = tuple(sorted((x,) + rows[0][1:]))
        tampered[i] = tuple(sorted(0 if a == x else a for a in rows[i]))
        require(Counter(a for b in rows for a in b) ==
                Counter(a for b in tampered for a in b), "test setup")
        rejects(check, sorted(tampered), "pair ")


if __name__ == "__main__":
    expected = regenerate((HERE / "gdd_18_15.json").read_bytes())
    raw = (HERE / "blocks_18_15.txt").read_bytes()
    actual = parse(raw)
    for name, rows in [("regenerated", expected), ("file", actual)]:
        print(name, "distinct blocks, cross once, inside absent:", check(rows))
    require(expected == actual, "recipe differs")
    require(raw == "".join(" ".join(map(str, b)) + "\n" for b in expected).encode(), "bytes")
    require(sha256(raw).hexdigest() == HASH, "digest")
    test(actual)
    print("PASS: 63 per point, 36,315 pairs per check, 11 negative tests,", HASH)
