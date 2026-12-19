"""Verify a canonical fifteen-team schedule. Usage: python audit_pairs.py G FILE"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import sys


def require(ok, why):
    if not ok:
        raise ValueError(why)


def encode(rows):
    return b''.join((' '.join(map(str, row)) + '\n').encode() for row in rows)


def check(g, data):
    v = 15*g
    require(g > 0 and g % 2 == 0, 'size')
    lines = data.split(b'\n')
    require(lines.pop() == b'' and len(lines) == 21*g*g//2, 'line count or terminator')
    count = Counter()
    degree = Counter()
    last = ()
    for line in lines:
        require(re.fullmatch(rb'(?:0|[1-9][0-9]*)(?: (?:0|[1-9][0-9]*)){4}', line), 'syntax')
        row = tuple(map(int, line.split()))
        require(row > last and row == tuple(sorted(row)), 'order or duplicate')
        require(row[-1] < v and len({x % 15 for x in row}) == 5, 'points or teams')
        last = row
        degree.update(row)
        count.update(combinations(row, 2))
    require(all(degree[x] == 7*g//2 for x in range(v)), 'degree')
    cross = within = 0
    for a, b in combinations(range(v), 2):
        expected = (b-a) % 15 != 0
        if count[a, b] != expected:
            raise ValueError(f'pair {a},{b}')
        cross += expected
        within += not expected
    require(cross == 105*g*g and within == 15*g*(g-1)//2, 'totals')
    return len(lines), 7*g//2, cross, within


def exercise(g, data):
    rows = [tuple(map(int, s.split())) for s in data.splitlines()]
    tail = data[data.index(b'\n')+1:]
    bad = [data[:-1], data+b'\n', tail, b'0'+data, b'-'+data, data.replace(b' ', b'\t', 1),
           data.replace(b' ', b'  ', 1), b'\xff'+data, data.replace(b'\n', b'\r\n', 1),
           encode([rows[1]])+tail, encode([rows[0][1:]])+tail, encode([(0,1,2,3,4,5)])+tail,
           encode([(0,1,2,3,15)])+tail, encode([(0,0,1,2,3)])+tail,
           encode(rows[:-1]+[(15*g-4,15*g-3,15*g-2,15*g-1,15*g)])]
    for broken in bad:
        try:
            check(g, broken)
        except ValueError:
            continue
        raise RuntimeError('accepted corruption')
    # Swap two teammates in just two blocks, preserving degrees and team profiles.
    for i in range(10):
        a = rows[i][0]
        b = (a+15) % (15*g)
        j = next(k for k,r in enumerate(rows) if b in r)
        trial = rows.copy()
        for k,x,y in [(i,a,b),(j,b,a)]:
            trial[k] = tuple(sorted((set(rows[k])-{x})|{y}))
        try:
            check(g, encode(sorted(trial)))
        except ValueError as e:
            require(str(e).startswith('pair '), 'wrong rejection reason')
            continue
        raise RuntimeError('accepted trade')
    relabel = encode(sorted(tuple(sorted(15*g-1-x for x in r)) for r in rows))
    check(g, relabel)
    print(len(bad)+10, 'rejected, valid relabelling accepted')


if __name__ == '__main__':
    size, path = sys.argv[1:]
    raw = Path(path).read_bytes()
    print(len(raw), sha256(raw).hexdigest(), check(int(size), raw))
    exercise(int(size), raw)
