"""Index-one 5-GDD 58^15. Python 3.10+, no dependencies."""
from collections import Counter
from itertools import combinations, product
from hashlib import sha256
from pathlib import Path

# Public 58-row construction in eleven-groups/PLANE.md, using GF(8).
def mul(a, b):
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
    rows = [(x, y) for x in range(9) for y in range(8)
            if x in (0, 8) or y not in {mul(x, x), mul(2, mul(x, x))}]
    groups = [[p for p, (x, _) in enumerate(rows) if x == i] for i in range(9)]
    lines = [[p for p, (x, y) in enumerate(rows)
              if (y == m if x == 8 else y == mul(m, x) ^ t)]
             for m, t in product(range(8), repeat=2)]
    return groups, lines


def grid5():
    # Difference matrix modulo 15, all-zero column omitted.
    d = [[0]*14, list(range(1,15)), [2,5,7,9,12,4,1,14,11,3,6,8,10,13],
         [6,3,14,10,7,13,4,11,2,8,5,1,12,9],
         [10,6,1,11,2,7,12,3,8,13,4,14,9,5]]
    return [[15*i+(x+t)%15 for i,x in enumerate(c)] for c in zip(*d) for t in range(15)]


def grid7():
    starters = [[0,20,37,78,100], [0,16,41,69,89], [0,17,53,71,81],
                [0,18,72,80,96], [0,28,35,49,104], [0,23,43,85,99], [0,27,40,74,94]]
    def image(x):
        r,y = divmod(x,15)
        a,b = divmod(y,3)
        return 15*((r*(2**i)+s)%7)+3*((a+i)%3 if a<3 else a)+(b+t)%3
    for s,i,t in product(range(7),range(3),range(3)):
        for row in starters:
            yield [image(x) for x in row]


def grid9():
    starters = [[0,16,48,43,131], [0,17,108,104,55], [0,18,70,76,99],
                [0,22,42,106,63], [0,28,37,69,102], [0,41,98,87,119]]
    def image(x):
        r,y = divmod(x,15)
        return 15*((sign*r+s)%9)+(14 if y==14 else 7*(y//7)+(y+t)%7)
    for sign,s,t in product((1,-1),range(9),range(7)):
        for row in starters:
            yield [image(x) for x in row]


def fill6():
    # Forbes (2023), Theorem 2.1
    full = [[80,41,45,18,25],[0,1,41,67,88],[0,21,29,63,73],[0,14,39,40,71],
            [0,5,34,81,83],[0,4,13,16,84],[0,8,32,52,85],[0,11,17,42,79]]
    return [[(x+t)%90 for x in row] for row in full for t in range(0,90,2)] + [
        list(range(j,90,18)) for j in range(18)]


def fill8():
    # Ling (1996), Chapter 3 Lemma 5. Last group is infinity.
    full = [[0,4,9,10,12],[0,20,37,52,88],[0,29,48,55,78],[0,22,40,65,81]]
    short = [[0,13,46,67],[0,11,38,73]]
    def label(x):
        return 15*(x//14)+x%14
    for t in range(112):
        for row in full:
            yield [label((x+t)%112) for x in row]
        for i,row in enumerate(short):
            yield [label((x+t)%112) for x in row]+[15*(4*i+t%4)+14]


def verify(n, blocks, ok, sizes=(5,)):
    counts = Counter()
    for b in blocks:
        if len(b) not in sizes or len(b)!=len(set(b)) or not all(0<=x<n for x in b):
            raise ValueError(b)
        counts.update(combinations(sorted(b),2))
    expected = Counter(pair for pair in combinations(range(n),2) if ok(*pair))
    if counts!=expected:
        raise ValueError((n,(counts-expected).most_common(3),(expected-counts).most_common(3)))
    print(n, len(blocks), len(counts))


def assemble():
    groups,lines = master()
    print(Counter(map(len,groups)),Counter(map(len,lines)))
    verify(58,groups+lines,lambda x,y:True,(5,6,7,8,9))
    tables = {5:grid5(),7:list(grid7()),9:list(grid9()),6:fill6(),8:list(fill8())}
    for k,rows in tables.items():
        verify(15*k,rows,lambda x,y: x%15!=y%15 and (k%2==0 or x//15!=y//15))
    blocks = sorted(tuple(sorted(15*piece[x//15]+x%15 for x in row))
                    for piece in groups+lines for row in tables[len(piece)])
    verify(870,blocks,lambda x,y:x%15!=y%15)
    if len(set(blocks))!=35322 or Counter(x for b in blocks for x in b)!=dict.fromkeys(range(870),203):
        raise ValueError("totals")
    return blocks


if __name__ == "__main__":
    data = "".join(" ".join(map(str,b))+"\n" for b in assemble()).encode()
    print(sha256(data).hexdigest())
    Path(__file__).with_name("blocks_58_15.txt").write_bytes(data)
