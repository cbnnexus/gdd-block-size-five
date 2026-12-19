"""Check expanded schedules against the definition, with no symmetry assumptions."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys

def require(test, msg):
    if not test:
        raise ValueError(msg)

def check(g,u,rows):
    v=g*u
    require(len(rows)==v*g*(u-1)//20,'block count')
    pairs=Counter()
    degrees=Counter()
    blocks=set()
    for row in rows:
        require(len(row)==5 and all(type(x)==int and 0<=x<v for x in row),'labels')
        require(len({x%u for x in row})==5,'teams')
        b=tuple(sorted(row))
        require(b not in blocks,'repeated block')
        blocks.add(b)
        degrees.update(b)
        pairs.update(combinations(b,2))
    require(all(degrees[x]==g*(u-1)//4 for x in range(v)),'degree')
    for x,y in combinations(range(v),2):
        require(pairs[x,y]==int(x%u!=y%u),f'pair {x} {y}')
    return len(blocks),len(pairs),v*(v-1)//2-len(pairs),degrees[0]

def damage(g,u,rows):
    a,*rest=map(list,rows)
    for b in rest:
        if not set(b)&set(a) and a[0]%u not in [x%u for x in b] and b[0]%u not in [x%u for x in a]:
            b[0],a[0]=a[0],b[0]
            break
    else:
        raise RuntimeError('no swap')
    for bad,err in [(rows[1:],'block count'),(rows[:-1]+rows[:1],'repeated block'),
                    ([[g*u]+list(rows[0][1:])]+rows[1:],'labels'),
                    ([[rows[0][1]]+list(rows[0][1:])]+rows[1:],'teams'),
                    ([a]+rest,'pair ')]:
        try:
            check(g,u,bad)
        except ValueError as e:
            require(str(e).startswith(err),str(e))
        else:
            raise RuntimeError('accepted damage')

def read(file):
    return [list(map(int,line.split())) for line in Path(file).read_text('ascii').splitlines()]

if __name__=='__main__':
    g,u=map(int,sys.argv[1:3])
    rows=read(sys.argv[3])
    print('blocks, eligible, forbidden, degree',check(g,u,rows))
    damage(g,u,rows)
    print('rejected 5 corruptions')
