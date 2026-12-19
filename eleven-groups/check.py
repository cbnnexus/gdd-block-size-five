"""Exhaustive verifier on explicit blocks, with teams given by label mod 11."""
from itertools import combinations
from pathlib import Path
import re
import sys

def parse(data, count, n):
    rows = data.split(b'\n')
    if len(rows) != count + 1 or rows[-1]:
        raise ValueError(f'expected {count} LF-terminated lines')
    for i, row in enumerate(rows[:-1], 1):
        if not re.fullmatch(rb'(?:0|[1-9][0-9]{0,2})(?: (?:0|[1-9][0-9]{0,2})){4}', row):
            raise ValueError(f'malformed line {i}')
        block = tuple(sorted(map(int, row.split())))
        if block[-1] >= n or len({p % 11 for p in block}) != 5:
            raise ValueError(f'range or team error on line {i}')
        yield block

def check(g, data):
    if g not in (14,18,22,26,38,58):
        raise ValueError('unknown size')
    n = 11*g
    blocks = set()
    replication = [0]*n
    hits = [[0]*n for _ in range(n)]
    for b in parse(data, n*g//2, n):
        if b in blocks:
            raise ValueError(f'duplicate block {b}')
        blocks.add(b)
        for x in b:
            replication[x] += 1
        for x,y in combinations(b, 2):
            hits[x][y] += 1
    if replication != [5*g//2]*n:
        raise ValueError('incorrect point counts')
    for x,y in combinations(range(n),2):
        if hits[x][y] != int(x%11 != y%11):
            raise ValueError(f'{x},{y} hit {hits[x][y]} times')
    print(f'g={g} PASS  points={n} blocks={len(blocks)} r={5*g//2}'
          f' cross={55*g*g} internal={n*(g-1)//2}')

if __name__ == '__main__':
    check(int(sys.argv[1]), Path(sys.argv[2]).read_bytes())
