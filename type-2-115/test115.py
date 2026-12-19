"""Check the short difference lists, class partitions, and byte-for-byte expansion."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import generate115 as g
from verify115 import require, check

def same(xs, ys, what):
    require(Counter(xs) == Counter(ys), what)

def small():
    def d(x,y):
        return ((y//5-x//5)%5, (y-x)%5)
    cross = []
    within = [[],[]]
    for r in g.SMALL:
        for x,y in combinations(sorted(r),2):
            if x//25 == y//25:
                within[x//25].extend((d(x,y),d(y,x)))
            else:
                cross.append(d(x,y))
    same(cross, ((u,v) for u,v in product(range(5),repeat=2) if u or v), "small cross")
    for w in within:
        same(w, ((u,v) for u,v in product(range(5),repeat=2) if v and u!=v), "small inside")

def core():
    edges = Counter()
    for r in g.CORE:
        for x,y in combinations(sorted(r),2):
            a,b=x//9,y//9
            d=(y-x)%9
            edges[a,b,d if a!=b else min(d,9-d)] += 1
    for a,b in combinations(range(4),2):
        same([d for i,j,d in edges.elements() if (i,j)==(a,b)],
             range(int(a//2==b//2),9),"core cross")
    for i,ds in enumerate([[1,2,3,4],[2,3],[1,4],[2,3]]):
        same([d for a,b,d in edges.elements() if a==b==i],ds,"core within")

def frames():
    for i,rows in enumerate([g.A,g.B,g.C]):
        def key(x,y):
            a,b = x%9,y%9
            return (a%3,b%3,(y//9-x//9)%5,(b-a)%9)
        def sig(x,y):
            return min(key(x,y),key(y,x))
        def allowed(x,y):
            c=x//9==y//9
            d=min((x-y)%9,(y-x)%9)
            if not i: return not c
            return d!=0 and (not c or d not in (1,4-i))
        goal={sig(x,y) for x,y in combinations(range(45),2) if allowed(x,y)}
        require(len(goal)==54,"frame target")
        same((sig(x,y) for r in rows for x,y in combinations(r,2)),goal,"frame")
    for i in range(4):
        same(g.PI[i],range(9),"pi")
        for x in range(9):
            for k in range(3):
                require(g.PI[i][g.field(x,k,i)] == (g.PI[i][x]+3*k*(i!=0))%9,"offset")
    for x in range(9):
        require(len({r[x] for r in g.F})==4,"column slopes")
    groups=list(g.rounds())
    require(len(groups)==50,"class count")
    ordinary=[g.point(i,c,y) for i,c,y in product(range(4),range(5),range(9))]
    for group in groups:
        require(len(group)==45 and all(len(r)==4 for r in group),"class sizes")
        same((x for r in group for x in r),ordinary,"parallel class")

if __name__=="__main__":
    small()
    core()
    frames()
    rows=[sorted(r) for r in g.design()]
    data="".join(" ".join(map(str,r))+"\n" for r in rows).encode("ascii")
    require(Path(__file__).with_name("blocks115.txt").read_bytes()==data,"schedule mismatch")
    print("Differences, 50 classes and schedule bytes pass.")
    print(check(rows))
