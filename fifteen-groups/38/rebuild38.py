"""Recover the schedule from the proof by closing under generating permutations."""
import re
from pathlib import Path

g = 38
home = Path(__file__).resolve().parent
proof = (home / f'PROOF{g}.md').read_text(encoding='utf8')
seeds = [tuple(map(int, s.split(', '))) for s in
         re.findall(r'`\(([0-9, ]+)\)`', proof)]
rows = []


def orbit(seed, generators, n):
    known = {tuple(sorted(seed))}
    todo = list(known)
    while todo:
        b = todo.pop()
        for perm in generators:
            image = tuple(sorted(perm(x) for x in b))
            if image not in known:
                known.add(image)
                todo.append(image)
    if len(known) != n:
        raise ValueError(seed)
    rows.extend(known)


def label(i):
    return 15*(i % 32)+i//32


def times8(v):
    v <<= 3
    while v >= 16:
        v ^= 19 << (v.bit_length()-5)
    return v


def rotate(y):
    row, t = divmod(y, 15)
    if row < 32:
        row = (row & 16) + times8(row % 16)
    return 15*row + t//5*5 + (t+1) % 5


def flip(y):
    row, t = divmod(y, 15)
    return 15*(row ^ (16 if row < 32 else 1))+t


gens = [rotate, flip, lambda y: 15*(y//15)+(y+5) % 15,
        lambda y: 15*((y//15)^1)+y % 15 if y < 480 else y]
for u in (13, 4, 9, 10):
    v = u
    subgroup = []
    for c in range(5):
        subgroup.append(15*(v ^ u)+c)
        v = times8(v)
    orbit(subgroup, gens, 96)
for seed in seeds[:9]:
    orbit(map(label, seed), gens, 480)
for i, seed in enumerate(seeds[9:30]):
    orbit([480+30*(i//7), *map(label, seed)], gens, 480)
for seed in seeds[30:] + [(0,18,36,54,72), (1,19,37,55,73)]:
    orbit([480+x for x in seed], [lambda y: 480+(y-480+2) % 90],
          9 if seed[1] in (18,19) else 45)

data = ''.join(' '.join(map(str, r))+'\n' for r in sorted(rows)).encode()
if data != (home / f'blocks_{g}_15.txt').read_bytes():
    raise ValueError('regeneration mismatch')
print(len(rows), 'blocks, identical bytes')
