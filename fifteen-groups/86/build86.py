"""Index-one 5-GDD of type 86^15, Python 3.10+ standard library."""
from array import array
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path


# Entries are column + 15*bit. None means the row is absent.
LONG = {
    5: [(0,5,7,17,28), (0,7,2,24,25), (0,17,19,16,23),
        (0,24,13,25,29), (0,26,25,7,21)],
    6: [(10,7,11,18,0,None), (3,1,12,21,None,0), (2,23,13,7,None,0),
        (22,11,24,4,None,0), (10,27,19,5,None,0), (6,29,16,17,None,0),
        (25,9,8,26,None,0), (20,28,18,14,None,0)],
}
SHORT = {5: [6,9,12], 6: [3,6]}


def grid(k):
    # Each row has two points in each of 15 columns.
    def develop(seed, shifts):
        for r, a, b in product(shifts, range(15), range(2)):
            m = 4 if k == 5 and b else 1
            yield tuple(30 * ((i+r)%5 if i<5 else 5)
                        + 15 * (b ^ (x//15)) + (a+m*x)%15
                        for i,x in enumerate(seed) if x is not None)
    for t in SHORT[k]:
        yield from develop([(i*t)%15 for i in range(5)], [0])
    for seed in LONG[k]:
        yield from develop(seed, range(5))


def mul8(a, b):
    # Polynomial basis, modulus X^3 + X + 1
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a >= 8:
            a ^= 11
    return z


def master():
    groups = [list(range(i,i+8)) for i in range(0,40,8)] + [[40,41,42]]
    lines = [tuple(8*i + (a ^ mul8(i,b)) for i in range(5)) +
             ((40+b,) if b<3 else ()) for a,b in product(range(8),repeat=2)]
    return groups, lines


def fill6() -> list[tuple[int, ...]]:
    """5-GDD of type 6^15 (378 blocks) from Forbes (2023), Theorem 2.1."""
    full = [
        (80, 41, 45, 18, 25),
        (0, 1, 41, 67, 88),
        (0, 21, 29, 63, 73),
        (0, 14, 39, 40, 71),
        (0, 5, 34, 81, 83),
        (0, 4, 13, 16, 84),
        (0, 8, 32, 52, 85),
        (0, 11, 17, 42, 79),
    ]
    blocks = [tuple((x + t) % 90 for x in row) for row in full for t in range(0, 90, 2)]
    blocks.extend(tuple(range(j, 90, 18)) for j in range(18))
    return blocks


def fill4() -> list[tuple[int, ...]]:
    """5-GDD of type 4^15 (168 blocks) from the (61,5,1) difference family mod 61 minus point 0.
    The 15 blocks through point 0 define the 15 groups of size 4; relabel group j (0..14)
    as {15*r + j : r in 0..3}."""
    base = [(0, 1, 15, 43, 50), (0, 2, 40, 10, 34), (0, 3, 16, 25, 20)]
    bibd = [tuple(sorted((x + t) % 61 for x in b)) for b in base for t in range(61)]
    groups0 = sorted(tuple(x for x in b if x != 0) for b in bibd if 0 in b)
    assert len(groups0) == 15 and all(len(g) == 4 for g in groups0)
    relabel: dict[int, int] = {}
    for team, grp in enumerate(groups0):
        for row, pt in enumerate(grp):
            relabel[pt] = 15 * row + team
    assert len(relabel) == 60
    return [tuple(relabel[x] for x in b) for b in bibd if 0 not in b]


def fill16() -> list[tuple[int, ...]]:
    """5-GDD of type 16^15 (2,688 blocks) by inflating 4^15 by TD(5,4) over GF(4).
    GF(4) = GF(2)[X]/(X^2 + X + 1): elements 0, 1, 2=X, 3=X+1."""
    gf4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    # The five columns represent distinct projective directions over GF(4).
    td54: list[tuple[int, int, int, int, int]] = []
    for a in range(4):
        for b in range(4):
            td54.append((a, b, a ^ b, a ^ gf4_mul[2][b], a ^ gf4_mul[3][b]))
    assert len(td54) == 16

    base4 = fill4()
    assert len(base4) == 168
    blocks: list[tuple[int, ...]] = []
    for blk in base4:
        # Each point x = 15*r + team in 0..59 inflates to 4 rows: 4*r + c (c in 0..3) in the same team!
        for t in td54:
            blocks.append(tuple(15 * (4 * (x // 15) + c) + (x % 15) for x, c in zip(blk, t)))
    assert len(blocks) == 2688
    return blocks


def verify_local(n: int, blocks: list[tuple[int, ...]], ok_fn, sizes=(5,)) -> None:
    counts = array("I", [0]) * (n * n)
    seen = set()
    for b in blocks:
        assert len(b) in sizes
        canon = tuple(sorted(b))
        assert len(set(canon)) == len(canon) and all(0 <= x < n for x in canon)
        assert canon not in seen
        seen.add(canon)
        for i in range(len(canon)):
            a = canon[i]
            for j in range(i + 1, len(canon)):
                c = canon[j]
                counts[a * n + c] += 1
                counts[c * n + a] += 1
    for a in range(n):
        for b in range(a + 1, n):
            exp = 1 if ok_fn(a, b) else 0
            assert counts[a * n + b] == exp, (n, a, b, counts[a * n + b], exp)


def assemble():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    groups, lines = master()
    verify_local(43, lines, lambda a,b: a//8 != b//8, (5,6))
    assert Counter(map(len,lines)) == {5:40, 6:24}
    grids = {k:list(grid(k)) for k in (5,6)}
    for k, rows in grids.items():
        verify_local(30*k, rows, lambda a,b: a%15 != b%15 and a//30 != b//30)
    fills = {3:fill6(), 8:fill16()}
    for k, rows in fills.items():
        verify_local(30*k, rows, lambda a,b: a%15 != b%15)
    blocks = []
    for parts, local in [(lines, grids), (groups, fills)]:
        for part in parts:
            for row in local[len(part)]:
                blocks.append(tuple(sorted(30*part[x//30] + x%30 for x in row)))
    blocks.sort()
    assert len(blocks) == 77658
    verify_local(1290, blocks, lambda a,b: a%15 != b%15)
    assert Counter(x for b in blocks for x in b) == dict.fromkeys(range(1290),301)
    print("86^15 PASS. 1290 points, 77658 blocks, degree 301, 776580 cross, 54825 same.")
    return blocks


if __name__ == "__main__":
    blocks = assemble()
    data = "".join(" ".join(map(str, b)) + "\n" for b in blocks).encode("ascii")
    digest = sha256(data).hexdigest()
    out = Path(__file__).with_name("blocks_86_15.txt")
    out.write_bytes(data)
    print(f"Wrote {out} ({len(data)} bytes), SHA-256 = {digest}")
