"""Generate the two-layer schedule and optional factor-five inflation."""
from pathlib import Path
from itertools import combinations
import sys

def starters(u):
    n=5*u
    m=next(i for i in range(1,n) if i%u==1 and i%5==4)
    B=[list(map(int,line.split())) for line in Path(f'start{u}.txt').read_text('ascii').splitlines()]
    B+=[[(1-x//n)*n+x*m%n for x in row] for row in B[4:]]
    if len(B)!=u-1: raise ValueError('starter count')
    D=[[],[],[]]
    for b in B:
        for x,y in combinations(sorted(b),2):
            d=(y-x)%n
            if x//n==y//n:
                D[x//n].append(min(d,n-d))
            else:
                D[2].append(d)
    for j in range(3):
        if sorted(D[j])!=[d for d in range(1,(n if j==2 else n//2+1)) if d%u]:
            raise ValueError(f'differences {j}')
    return B

def build(u):
    n=5*u
    return [sorted(x//n*n+(x+t)%n for x in row) for row in starters(u) for t in range(n)]

def inflate(rows,v):
    for row in rows:
        for a in range(5):
            for b in range(5):
                yield sorted(x+v*((a+i*b)%5) for i,x in enumerate(row))

def write(path,rows):
    with open(path,'w',encoding='ascii',newline='\n') as f:
        for b in rows: print(*b,file=f)

if __name__=='__main__':
    u=int(sys.argv[1])
    rows=build(u)
    write(f'blocks10-{u}.txt',rows)
    if u==27:
        write('blocks50-27.txt',inflate(rows,270))
