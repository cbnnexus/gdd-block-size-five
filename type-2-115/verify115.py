"""Read the 230-person schedule directly. No generator or other imports required."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

def require(ok, why):
    if not ok:
        raise ValueError(why)

def check(rows):
    require(len(rows) == 2622, "wrong row count")
    seen = set()
    freq = Counter()
    hits = Counter()
    for b in rows:
        require(len(b) == len(set(b)) == 5, "wrong block size or repeated label")
        require(all(type(x) is int and 0 <= x < 230 for x in b), "invalid label")
        key = tuple(sorted(b))
        require(key not in seen, "duplicate block")
        seen.add(key)
        freq.update(b)
        hits.update(combinations(key, 2))
    missing = repeated = forbidden = absent = once = 0
    for x, y in combinations(range(230), 2):
        n = hits[x, y]
        if y-x == 115:
            forbidden += n
            absent += n == 0
        else:
            missing += n == 0
            repeated += max(n-1, 0)
            once += n == 1
    require((missing, repeated, forbidden, absent, once) == (0,0,0,115,26220),
            f"{missing} missing, {repeated} extra, {forbidden} forbidden")
    require(all(freq[i] == 57 for i in range(230)), "wrong replication count")
    return f"{len(seen)} distinct blocks, 57 per person, {once} cross pairs once, {absent} partners absent"

def tests(rows):
    def damaged():
        yield rows[1:]
        yield rows + [rows[0]]
        yield [rows[1][::-1]] + rows[1:]
        for j in range(0, len(rows), 41):
            b = rows[j]
            partner = (b[0]+115)%230
            fresh = next(x for x in range(230) if x not in b and x != partner)
            for w in (b[:-1], b+[partner], b[:4]+[b[0]], b[:4]+[partner],
                      b[:4]+[-1], b[:4]+[230], b[:4]+[fresh]):
                yield rows[:j] + [w] + rows[j+1:]
    for count, bad in enumerate(damaged(), 1):
        try:
            check(bad)
        except ValueError:
            continue
        raise AssertionError(f"accepted damaged schedule {count}")
    return count

if __name__ == "__main__":
    args = [x for x in sys.argv[1:] if x != "--test"]
    path = Path(args[0]) if args else Path(__file__).with_name("blocks115.txt")
    rows = [list(map(int,line.split())) for line in path.read_text("ascii").splitlines()]
    print(check(rows))
    if "--test" in sys.argv:
        print(tests(rows), "damaged schedules rejected")
