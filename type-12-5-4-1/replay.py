"""Regenerate from CONSTRUCTION.md and compare with the explicit GDD."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

here = Path(__file__).resolve().parent
digits = '0123456789AB'


def check(ok, why):
    if not ok:
        raise ValueError(why)


def build():
    doc = (here / 'CONSTRUCTION.md').read_text(encoding='utf8')
    tables = re.findall(r'~~~text\n[^\n]*\n(.*?)\n~~~', doc, re.S)
    raw, differences, coverage = tables
    rows = [line.split() for line in raw.splitlines() if line.strip()]
    check(len(rows) == 14, 'need fourteen rows')
    seeds, blocks, chart = [], [], [[] for _ in range(5)]
    for k, row in enumerate(rows):
        seed = {i: int(x) for i, x in enumerate(row[:5]) if x != '-'}
        check(all(x in range(12) for x in seed.values()), 'residue')
        seeds.append(seed)

        def shift(g):
            return [12*i + (x+g) % 12 for i, x in seed.items()]

        if k < 9:
            check(len(seed) == 5 and row[5:] == ['all'], 'long row')
            blocks.extend(shift(g) for g in range(12))
        else:
            check(set(range(5)) - seed.keys() == {k-9}, 'short row')
            hs = list(map(int, row[5:]))
            check([h % 3 for h in hs] == [0, 1, 2], 'shift representatives')
            for i in range(5):
                chart[i].append(''.join(digits[(seed[i]+h) % 12] for h in hs)
                                if i in seed else '---')
            for t, s in enumerate([60, 62, 61, 63]):
                blocks.extend(shift(h+3*t) + [s] for h in hs)

    diff_rows = []
    for i, j in combinations(range(5), 2):
        d = ''.join(digits[(r[j]-r[i]) % 12] for r in seeds if i in r and j in r)
        check(sorted(d) == list(digits), f'differences for {i}, {j}')
        diff_rows.append([f'{i}{j}', d[:9], d[9:]])
    check([r.split() for r in differences.splitlines()] == diff_rows, 'difference table')
    for i, line in enumerate(chart):
        check(sorted(''.join(line).replace('-', '')) == list(digits), f'coverage for {i}')
    expected = [[f'G{i}'] + line for i, line in enumerate(chart)]
    check([r.split() for r in coverage.splitlines()[1:]] == expected, 'coverage table')
    return sorted(blocks)


def verify(rows):
    check(len(rows) == 168, 'block count')
    check(all(len(b) == 5 and all(x in range(64) for x in b) and
              len({x // 12 for x in b}) == 5 for b in rows), 'invalid meeting')
    clean = sorted(sorted(b) for b in rows)
    check(len(set(map(tuple, clean))) == 168, 'repeated meeting')
    counts = Counter(pair for b in clean for pair in combinations(b, 2))
    for x, y in combinations(range(64), 2):
        check(counts[x, y] == int(x//12 != y//12), f'pair {x}, {y}')
    return clean


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    generated = build()
    if args.emit:
        for b in verify(generated):
            print(*b)
    else:
        lines = (here / 'blocks_12_5_4_1.txt').read_text(encoding='ascii').splitlines()
        check(all(re.fullmatch(r'[0-9]+( [0-9]+){4}', line) for line in lines), 'format')
        rows = [list(map(int, line.split())) for line in lines]
        check(verify(rows) == generated, 'file differs from construction')
        print('Verified both tables, 168 blocks and all 2016 pair multiplicities.')
