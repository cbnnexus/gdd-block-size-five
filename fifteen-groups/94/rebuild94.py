"""Expand all four ingredients and test each local design before assembly."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

root = Path(__file__).resolve().parent
seeds = json.loads((root / "ingredients.json").read_bytes())
recipe = root / "gdd_18_15.json"
r18 = json.loads((recipe if recipe.exists() else recipe.parent.parent / recipe.name).read_bytes())


def verify(n, rows, allowed, sizes=(5,)):
    pairs = Counter()
    for row in rows:
        if len(set(row)) != len(row) or len(row) not in sizes:
            raise ValueError(row)
        pairs.update(combinations(sorted(row), 2))
    if pairs != Counter(p for p in combinations(range(n), 2) if allowed(*p)):
        raise ValueError(f"pair check failed on {n} points")
    print(n, len(rows), len(pairs))


def fill4():
    # Recover the labelling of groups by first occurrence in the orbit traversal.
    family = [tuple(sorted((x + t) % 61 for x in base))
              for base in seeds["bibd61"] for t in range(61)]
    verify(61, family, lambda x, y: True)
    through = [row[1:] for row in family if row[0] == 0]
    labels = {x: 15*i+j for j, row in enumerate(through) for i, x in enumerate(row)}
    return [[labels[x] for x in row] for row in family if row[0]]


def fill18():
    return sorted({tuple(sorted((x+t) % 270 for x in row))
                   for row in r18["base_blocks"] + r18["short_blocks"]
                   for t in range(0, 270, 2)})


def grids():
    small = [[15*i + (x+j) % 15 for i, x in enumerate(col)]
             for col in zip(*seeds["dm15"], strict=True) if any(col) for j in range(15)]

    def action(p):
        x, y = divmod(p, 15)
        return 15*((a*x+b) % 19) + (14 if y == 14 else 7*(y//7)+(y+t) % 7)

    large = []
    for a, b, t in product((1, 7, 11), range(19), range(7)):
        large.extend([[action(p) for p in row] for row in seeds["mgdd19"]])
    return small, large


def master():
    # Row p encodes (i,v) as 19*i+v-1.
    groups = [list(range(18))]
    for a in range(19):
        groups.append([19*i+(a*i)%19-1 for i in range(1, 5)])
    lines = [list(range(j, j+19)) for j in range(18, 94, 19)]
    for b, a in product(range(1, 19), range(19)):
        lines.append([19*i+(a*i+b)%19-1 for i in range(5)])
    if sorted(sum(groups, [])) != list(range(94)):
        raise ValueError("partition")
    verify(94, groups + lines, lambda x, y: True, (4, 5, 18, 19))
    return groups, lines


def assemble():
    small, large = grids()
    tables = {4: fill4(), 18: fill18(), 5: small, 19: large}
    for k, rows in tables.items():
        verify(15*k, rows, lambda x, y: x%15 != y%15 and (k in (4, 18) or x//15 != y//15))
    groups, lines = master()
    return sorted(tuple(sorted(15*piece[p//15]+p%15 for p in row))
                  for piece in groups + lines for row in tables[len(piece)])


if __name__ == "__main__":
    design = assemble()
    verify(1410, design, lambda x, y: x%15 != y%15)
    data = "".join(" ".join(map(str, row))+"\n" for row in design).encode()
    print(sha256(data).hexdigest())
    if data != (root / "blocks_94_15.txt").read_bytes():
        raise ValueError("byte mismatch")
    print("byte match")
