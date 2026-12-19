"""Piece checks, full verification and mutation tests for plane.py."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from plane import blocks, encode, fill, grid, master
from check import check

def require(ok):
    if not ok:
        raise ValueError('piece mismatch')

def pieces():
    for n in [5,6,7,8,9]:
        rows=list((grid if n%2 else fill)(n))
        points=[(i,j) for i in range(n) for j in range(11)]
        require(all(len(b)==5 and len(set(b))==5 and set(b)<=set(points) for b in rows))
        actual=Counter(p for b in rows for p in combinations(sorted(b),2))
        target=Counter((x,y) for x,y in combinations(points,2)
                       if x[1]!=y[1] and (n%2==0 or x[0]!=y[0]))
        require(actual==target)
        print(n,len(rows),len(actual))
    groups=list(master())
    require(Counter((k,len(b)) for k,b in groups)==
            {(True,6):7,(True,8):2,(False,5):7,(False,7):42,(False,9):15})
    require(sorted(i for k,b in groups if k for i in b)==list(range(58)))
    require(Counter(p for k,b in groups for p in combinations(sorted(b),2))==
            Counter(combinations(range(58),2)))

def damage(data):
    lines=data.splitlines(keepends=True)
    for bad in [b'',data[:-1],data+b'\n',data+lines[0],data[len(lines[0]):],
                data.replace(b' ',b'  ',1),data.replace(b'\n',b'\r\n',1)]:
        yield bad
    for line in (lines[1],b'1 1 2 3 4\n',b'1 2 3 4 638\n',b'0 1 2 3 11\n',
                 b'1 2 3 4\n',b'-1 2 3 4 5\n',b'00 1 2 3 4\n'):
        yield line+data[len(lines[0]):]
    rows=list(blocks())
    for i in range(0,len(rows),997):
        x=rows[i][0]
        y=(x+11)%638
        k=next(k for k,r in enumerate(rows) if y in r)
        damaged=rows.copy()
        damaged[i]=[y]+rows[i][1:]
        damaged[k]=[x if z==y else z for z in rows[k]]
        yield encode(damaged)

if __name__=='__main__':
    pieces()
    data=encode(blocks())
    require(data==Path('blocks58.txt').read_bytes())
    print(sha256(data).hexdigest())
    check(58,data)
    for count,bad in enumerate(damage(data),1):
        try:
            check(58,bad)
        except ValueError:
            continue
        raise RuntimeError('bad input passed')
    print(count,'bad inputs rejected')
