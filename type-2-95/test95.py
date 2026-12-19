"""Check the small and large difference tables, resolution and schedule."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import generate95 as g
from verify95 import check, require

def same(xs,ys,what):
    require(Counter(xs)==Counter(ys), what)

def small():
    counts=[[],[],[]]
    for r in g.SMALL:
        for x,y in combinations(sorted(r),2):
            d=(y-x)%21
            if x//21==y//21:
                counts[x//21].append(min(d,21-d))
            else:
                counts[2].append(d)
    same(counts[0],range(1,11),"small layer 0")
    same(counts[1],range(1,11),"small layer 1")
    same(counts[2],range(1,21),"small cross")

def signature(x,y):
    i,a=divmod(x,37)
    j,b=divmod(y,37)
    d=(b-a)%37
    if i==j:
        return i,i,min(d,37-d)
    if (i-j)%2==0:
        return (i,j,d) if i<j else (j,i,(-d)%37)
    return (i,j,d) if (j-i)%4==1 else (j,i,(-d)%37)

def compress(sig):
    i,j,d=sig
    if i==j: k=i%2
    elif (i-j)%2==0: k=2+i%2
    else: k=4+i%2
    return k,min(s*h*d%37 for h in g.H for s in ([1,-1] if k<4 else [1]))

def differences():
    base=[]
    inner=list(g.internal())
    def decode(x):
        return 37*(2*(x//95)+(x%95)//37)+(x%95)%37
    for j in range(0,len(inner),37):
        base.append([decode(x) for x in inner[j]])
    for r in g.ROWS+[g.T]:
        base.extend(g.family(r))
    target=[(i,i,d) for i in range(4) for d in range(1,19)]
    target+=[(i,i+2,d) for i in (0,1) for d in range(1,37)]
    target+=[(i,(i+1)%4,d) for i in range(4) for d in range(37)]
    same((signature(x,y) for r in base for x,y in combinations(r,2)),target,"292 differences")
    groups=[base[:4]]+[[r] for r in g.ROWS+[g.T]]
    for j,group in enumerate(groups):
        c=Counter(compress(signature(x,y)) for r in group for x,y in combinations(r,2))
        print(j,*(sorted(d for k,d in c if k==col and d) for col in range(6)))

if __name__=="__main__":
    small()
    differences()
    rounds=list(g.rounds())
    require(len(rounds)==42,"wrong number of classes")
    for cl in rounds:
        require(len(cl)==37 and all(len(r)==4 for r in cl),"class size")
        same((x for r in cl for x in r),[g.point(i,j) for i in range(4) for j in range(37)],"partition")
    rows=[sorted(r) for r in g.design()]
    data="".join(" ".join(map(str,r))+"\n" for r in rows).encode("ascii")
    require(Path(__file__).with_name("blocks95.txt").read_bytes()==data,"schedule mismatch")
    print("Differences, 42 classes and schedule bytes pass.")
    print(check(rows))
