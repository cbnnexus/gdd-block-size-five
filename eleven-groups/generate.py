"""Expand compact recipes and verify the difference criterion."""
from pathlib import Path
from itertools import combinations
from sys import argv
from check import parse

def generate(g, data):
    n = 11*g//2
    base = list(parse(data, g//2+2, 2*n))
    rows = base + [tuple((v+n)%(2*n) for v in b) for b in base[4:]]
    A,B,X = [],[],[]
    for r in rows:
        for x,y in combinations(sorted(r),2):
            d = (y-x)%n
            if x < n <= y:
                X.append(d)
            else:
                (A if x<n else B).append(min(d,n-d))
    if not sorted(A)==sorted(B)==[i for i in range(1,n//2+1) if i%11]:
        raise ValueError('within-layer differences')
    if sorted(X)!=[i for i in range(1,n) if i%11]:
        raise ValueError('cross-layer differences')
    def block(r,t):
        v=sorted(x//n*n+(x+t)%n for x in r)
        return (' '.join(map(str,v))+'\n').encode()
    return b''.join(block(r,t) for r in rows for t in range(n))

if __name__ == '__main__':
    g=int(argv[1])
    Path(argv[2]).write_bytes(generate(g,Path(f'{g}.txt').read_bytes()))
