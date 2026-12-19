"""Recover the schedule from the proof by closing under generating permutations."""
import re
from pathlib import Path

g = 22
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


def rotate(y):
    layer, coord = divmod(y, 165)
    x, team = divmod(coord, 15)
    return 165*layer + 15*((4*x) % 11) + (team+3) % 15


gens = [rotate, lambda y: y//165*165 + (y+15) % 165,
        lambda y: y//3*3 + (y+1) % 3]
for u in (7, 8, 9, 6):
    # Use actual subgroups instead of the translated starters.
    orbit([165+15*((4**c*u-u) % 11)+3*c for c in range(5)], gens, 33)
for seed in seeds:
    orbit(seed, gens, 165)

data = ''.join(' '.join(map(str, r))+'\n' for r in sorted(rows)).encode()
if data != (home / f'blocks_{g}_15.txt').read_bytes():
    raise ValueError('regeneration mismatch')
print(len(rows), 'blocks, identical bytes')
