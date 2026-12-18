"""Expand the thirteen rows of recipe.txt. Python 3.9+."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def shift(x, j):
    if 0 <= x < 192:
        return 96 * (x // 96) + (x + j) % 96
    if x == 192:
        return x
    if x in (193, 194):
        return 193 + (x - 193 + j) % 2
    raise ValueError(x)


def expand(rows):
    if len(rows) != 13 or any(len(r) != 5 for r in rows):
        raise ValueError("Expected 13 rows of five labels")
    for i, row in enumerate(rows):
        starters = [row]
        if i >= 6:
            if any(not 0 <= x < 192 for x in row):
                raise ValueError("Cannot swap a special point")
            starters.append([(x + 96) % 192 for x in row])
        for starter in starters:
            for j in range(48 if i == 0 else 96):
                yield sorted(shift(x, j) for x in starter)


if __name__ == "__main__":
    rows = [list(map(int, line.split())) for line in
            (ROOT / "recipe.txt").read_text(encoding="ascii").splitlines()]
    data = "".join(" ".join(map(str, b)) + "\n" for b in expand(rows))
    (ROOT / "blocks.txt").write_bytes(data.encode("ascii"))
