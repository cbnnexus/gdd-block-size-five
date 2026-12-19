"""A 5-GDD of type 58^11. See PLANE.md for the construction and sources."""
from itertools import combinations
from pathlib import Path

# Points are (row, team). In each local recipe rows start at zero.
def fill(n):
    """GDDs of type n^11. Ling, Chapter 3."""
    if n == 8:
        for b in [(0,1,3,7,59),(0,5,23,51,68),(0,8,21,35,47),(0,9,19,57,73)]:
            for t in range(88):
                yield [divmod((x+t)%88,11) for x in b]
    elif n == 6:
        seeds = [[(i,m*t) for i,m in enumerate([1,4,5,9,3])] for t in (2,4,10)]
        # Recomputed these three rows by exact cover.
        for r in [[(0,0),(1,10),(1,3),(5,8),(5,7)],
                  [(0,0),(2,4),(4,10),(4,5),(4,1)],
                  [(0,0),(2,2),(4,7),(4,6),(5,3)]]:
            for k in range(5):
                seeds.append([((i+k)%5 if i<5 else 5,x*4**k) for i,x in r])
        for r in seeds:
            for t in range(11):
                yield [(i,(x+t)%11) for i,x in r]
    else:
        raise ValueError(n)

seven=[
    [-1,-1,0,1,2,9,3],
    [-1,0,7,-1,3,9,6],
    [-1,0,10,9,-1,4,8],
    [-1,0,3,8,6,-1,4],
    [-1,0,2,10,7,6,-1],
    [0,5,2,-1,-1,1,7],
    [0,1,7,-1,2,4,-1],
]
def grid(n):
    """Cover pairs differing in both row and team."""
    if n==5:
        for m in range(1,11):
            for t in range(11):
                yield [(i,(t+i*m)%11) for i in range(5)]
    elif n==7:
        for r in seven:
            for k in range(3):
                for t in range(11):
                    yield [(3*(i//3)+(i+k)%3 if i<6 else i,(x+t)%11)
                           for i,x in enumerate(r) if x!=-1]
    elif n==9:
        for b in [(0,1,3,8,43),(0,4,24,34,53),(0,6,21,68,82),(0,12,25,51,83)]:
            for t in range(99):
                yield [((x+t)%9,(x+t)%11) for x in b]
    else:
        raise ValueError(n)

def mul(x,y):
    """GF(8), binary coefficients, modulus X^3+X+1."""
    s=0
    while y:
        if y&1:
            s ^= x
        y >>= 1
        x = (x<<1) ^ (11 if x&4 else 0)
    return s

def master():
    # Keep all eight points at infinity of finite slope. Omit the vertical one.
    f=range(8)
    points=[(x,y) for x in f for y in f
            if x==0 or y not in (mul(x,x),mul(2,mul(x,x)))]
    points += [(8,m) for m in f]
    for a in range(9):
        yield True,[i for i,(x,y) in enumerate(points) if x==a]
    for m in f:
        for t in f:
            yield False,[i for i,(x,y) in enumerate(points)
                         if (y==m if x==8 else y==mul(m,x)^t)]

def blocks():
    for internal,rows in master():
        for b in (fill if internal else grid)(len(rows)):
            yield sorted(11*rows[i]+j for i,j in b)

def encode(rows):
    return ''.join(' '.join(map(str,b))+'\n' for b in rows).encode()

if __name__=='__main__':
    Path('blocks58.txt').write_bytes(encode(blocks()))
