"""Recheck ingredients, direct coverage, regeneration and corruptions. Python 3.9+."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from hashlib import sha256

from check import require, read, check, damage
from seven import mul, A, F, CLASSES, build7
from combine import fill9, fill11, five, six, classes, build, scale
from generate import build as base27, inflate
from verify27 import main as verify27

def test_seven():
    G = range(60)
    inv = [next(i for i in G if mul(i,x)==0) for x in G]
    H = {*range(5),*range(55,60)}
    differences = Counter()
    for B,order in zip([A]+F,[1,2,1,1]):
        stabilizer = [i for i in G if {mul(i,x) for x in B}==set(B)]
        require(len(stabilizer)==order,'stabilizer')
        counts = Counter(mul(inv[x],y) for x,y in permutations(B,2))
        require(set(counts.values())=={order},'differences')
        differences.update(counts.keys())
    require(differences==Counter(set(G)-H),'coset coverage')
    actual = []
    for C in CLASSES:
        four = [tuple(sorted(mul(5*p+t,x) for x in F[k])) for k,p in C for t in range(5)]
        require(sorted(x for row in four for x in row)==list(G),'class of fours')
        actual.extend(four)
    allfour = {tuple(sorted(mul(i,x) for x in B)) for i in G for B in F}
    require(Counter(actual)==Counter(allfour),'missing translated four')
    print('Seven-group difference, stabilizer and resolution checks passed')

def test_six():
    # At t=r=p=0 each third row of class zero is a starter.
    D = [[],[],[]]
    for B in next(six())[::3]:
        for (i,x),(j,y) in combinations(B,2):
            if j==5:
                k=2
            else:
                k=min(j-i,5-j+i)-1
                if j-i>2:
                    x,y=y,x
            a,b=x//4,y//4
            D[k].append(((b-a)%3,(y%4)^scale(x%4,1+(a-b)%3)))
    for d in D:
        require(sorted(d)==list(product(range(3),range(4))),'six-cluster differences')
    print('Six-cluster table differences passed')

def parallel(m,n,rounds):
    pairs=Counter()
    v=m*n
    for C in rounds:
        require(sorted(x for row in C for x in row)==list(range(v)),'partition')
        for row in C:
            require(len(row)==4,'four')
            pairs.update(combinations(sorted(row),2))
    for x,y in combinations(range(v),2):
        require(pairs[x,y]==int(x//n!=y//n),'cluster pair')
    print(m,n,'resolvable,',len(pairs),'pairs')

def replay(g,u,rows):
    path=Path(f'blocks{g}-{u}.txt')
    raw=path.read_bytes()
    require(raw==''.join(' '.join(map(str,r))+'\n' for r in rows).encode(),'regeneration')
    B=read(path)
    print(path,sha256(raw).hexdigest(),check(g,u,B))
    damage(g,u,B)
    print('rejected 5 damaged schedules')

if __name__=='__main__':
    test_seven()
    test_six()
    for m,f in [(5,five),(6,six)]:
        parallel(m,12,([[12*i+x for i,x in row] for row in C] for C in f()))
        parallel(m,60,classes(m))
    for u,f in [(9,fill9),(11,fill11)]:
        print('special fill',u,check(10,u,list(f())))
    replay(10,7,build7())
    for u in [39,47]:
        replay(10,u,build(u))
    small=base27(27)
    replay(10,27,small)
    replay(50,27,inflate(small,270))
    verify27()
