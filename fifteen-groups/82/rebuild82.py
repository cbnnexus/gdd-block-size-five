"""Rebuild from seed data by closure under permutations. No builder imports."""
from itertools import combinations, product
from pathlib import Path
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Run without -O")


def orbit(seeds, *maps):
    seen = set()
    todo = list(seeds)
    while todo:
        b = tuple(sorted(todo.pop()))
        if b not in seen:
            seen.add(b)
            todo.extend(tuple(f(x) for x in b) for f in maps)
    return seen


def audit(n, blocks, relation, sizes=(5,)):
    # Delete edges from the required graph. A repeated or forbidden edge fails immediately.
    graph = [{v for v in range(u+1, n) if relation(u, v)} for u in range(n)]
    for block in blocks:
        assert len(block) in sizes and len(set(block)) == len(block)
        assert all(0 <= x < n for x in block)
        for x, y in combinations(sorted(block), 2):
            graph[x].remove(y)
    assert not any(graph)
    print(n, 'points,', len(blocks), 'blocks OK')


def master():
    fixed = [(0,13,28,40,54,63), (0,14,31,38,48,56), (0,15,23,36,53,60),
             (0,17,29,43,52,57), (0,20,27,37,45,58)]
    def shift(p):
        if p >= 71:
            return 71+(p-70)%11
        if p >= 66:
            return p
        return p-10 if p%11 == 10 else p+1

    def multiply(p):
        level = p//11
        return 11*(level%5+1 if level else 0) + 3*p%11

    fan = orbit([(1,7,22,31), (13,23,29,20), (16,41,39,21), (0,12,25,42,49,59)], multiply)
    assert len(fan) == 16 and sorted(p for b in fan for p in b) == list(range(66))
    lines = orbit([b+(71,) for b in fan]+[b+(66+i,) for i,b in enumerate(fixed)], shift)
    def group(i):
        return i%11 if i<66 else 11
    audit(82, lines, lambda x,y: group(x)!=group(y), (5,7))
    assert len(lines)==231 and sum(len(b)==7 for b in lines)==66
    return list(lines)+[tuple(x for x in range(82) if group(x)==g) for g in range(12)]


def transversal():
    # Multiply by X by shifting and reducing modulo X^2 + X + 1.
    for a,b in product(range(4),repeat=2):
        xb = (b<<1) ^ (7 if b>=2 else 0)
        yield (a,b,a^b,a^xb,a^xb^b)


def sixteen():
    td = list(transversal())
    for i,j in combinations(range(5),2):
        assert len({(r[i],r[j]) for r in td})==16
    bibd = orbit([(0,1,15,43,50), (0,2,40,10,34), (0,3,16,25,20)],lambda x:(x+1)%61)
    audit(61,bibd,lambda x,y: True)
    groups = sorted(row[1:] for row in bibd if row[0]==0)
    labels = {x:(g.index(x),j) for j,g in enumerate(groups) for x in g}
    small = [[labels[x] for x in b] for b in bibd if b[0]]
    audit(60, [[15*r+j for r,j in b] for b in small], cross)
    return [tuple(60*r+15*c+j for (r,j),c in zip(b,t)) for b in small for t in td]


def cross(x,y):
    return (x-y)%15 != 0


def make():
    five = [(0,15+i,30+a,45+b,60+c) for i,(a,b,c) in enumerate([
        (2,6,10),(5,3,6),(7,14,1),(9,10,11),(12,7,2),(4,13,7),(1,4,12),
        (14,11,3),(11,2,8),(3,8,13),(6,5,4),(8,1,14),(10,12,9),(13,9,5)],1)]
    def turn(x):
        r, j = divmod(x,15)
        return 15*(2*r%7)+((j+3)%9 if j<9 else j)
    seven = [(0,20,37,78,100),(0,16,41,69,89),(0,17,53,71,81),(0,18,72,80,96),
             (0,28,35,49,104),(0,23,43,85,99),(0,27,40,74,94)]
    six = [(80,41,45,18,25),(0,1,41,67,88),(0,21,29,63,73),(0,14,39,40,71),
           (0,5,34,81,83),(0,4,13,16,84),(0,8,32,52,85),(0,11,17,42,79),
           (0,18,36,54,72),(1,19,37,55,73)]
    patterns = {
        5: orbit(five, lambda x:x-14 if x%15==14 else x+1),
        7: orbit(seven, turn, lambda x:(x+15)%105, lambda x:x-2 if x%3==2 else x+1),
        6: orbit(six, lambda x:(x+2)%90),
        16: sixteen()
    }
    for k, rows in patterns.items():
        audit(15*k,rows,cross if k in (6,16) else lambda x,y:cross(x,y) and x//15!=y//15)
    result = []
    for support in master():
        for b in patterns[len(support)]:
            result.append(sorted(15*support[r]+j for r,j in map(lambda x:divmod(x,15), b)))
    assert len(result)==70602
    audit(1230,result,cross)
    data = ''.join(' '.join(map(str,b))+'\n' for b in sorted(result)).encode()
    assert data == Path(__file__).with_name('blocks_82_15.txt').read_bytes()
    print('Exact match', len(data), sha256(data).hexdigest())


if __name__ == '__main__':
    make()
