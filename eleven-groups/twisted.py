from pathlib import Path
from itertools import combinations
from check import parse
from sys import argv

def coordinates(g, x):
    n=11*g//2
    return (x//n, x%11, (x//11 if g==22 else x)%(g//2))

def label(g, layer, team, z):
    h=g//2
    i=team%11
    j=z%h
    return layer*11*h+i+11*(j if h==11 else ((j-i)*pow(11,-1,h))%h)

def generate(g,data):
    if g not in (22,26,38,58):
        raise ValueError("unexpected size")
    h=g//2
    base=[[coordinates(g,x) for x in b] for b in parse(data,h+2,11*g)]
    rows=base+[[(1-l,i,-j) for l,i,j in b] for b in base[4:]]
    seen=set()
    for b in rows:
        for (a,i,j),(c,k,m) in combinations(sorted(b),2):
            d,e=(k-i)%11,(m-j)%h
            if a==c and d>5:
                d,e=11-d,(-e)%h
            if d==0 or (a,c,d,e) in seen:
                raise ValueError("invalid difference")
            seen.add((a,c,d,e))
    if len(seen)!=20*h:
        raise ValueError("wrong difference count")
    return ''.join(' '.join(map(str,sorted(label(g,l,i+t,j+u) for l,i,j in row)))+'\n'
                   for row in rows for t in range(11) for u in range(h)).encode()

if __name__=="__main__":
    g=int(argv[1])
    Path(argv[2]).write_bytes(generate(g,Path(f"{g}.txt").read_bytes()))
