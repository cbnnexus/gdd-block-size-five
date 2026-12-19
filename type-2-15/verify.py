"""Regenerate and replay every case. Use Python 3.10+ with assertions."""
import os
import sys
from pathlib import Path
from subprocess import run
from collections import Counter
from itertools import product
from profiles import counts,solve,cases,canon

def call(*args,seconds=120):
    p=run(args,check=True,timeout=seconds,capture_output=True,text=True)
    if p.stderr: print(p.stderr)
    return p.stdout.strip().splitlines()

def audit():
    # Check color distribution coverage via direct tuples, and independently
    # expand the 27 balanced representatives to all 217 labeled profiles.
    def orbit(n):
        for a in range(1,5):
            for b in range(5):
                yield tuple(n[(a*i+b)%5] for i in range(5))
    raw={v for v in product(range(15),repeat=5) if sum(v)==15
         and sum(i*v[i] for i in range(5))%5==0
         and sum(i*i*v[i] for i in range(5))%5==0}
    assert raw=={v for n in counts(5) for v in orbit(n)}
    expanded=set()
    for i,(n,S) in enumerate(cases()):
        if i<2:continue
        for a in range(1,5):
            for b in range(5):
                t=tuple(sorted((tuple(p[(a*j+b)%5] for j in range(5)),m) for p,m in S.items()))
                expanded.add(t)
    assert len(expanded)==217
    assert expanded=={tuple(sorted(S.items())) for S in solve((3,)*5)}
    for S in expanded:
        assert sum(v for _,v in S)==42
        for i in range(5):
            for j in range(5):
                assert sum(p[i]*(p[j]-(i==j))*v for p,v in S)==(24 if i==j else 36)
    # Compute the rank of the augmented Gram matrix directly over F_5.
    A=[[7 if i==j else int(j!=(i^1)) for j in range(30)]+[7] for i in range(30)]
    A.append([7]*30+[42])
    r=0
    for j in range(31):
        k=next((k for k in range(r,31) if A[k][j]%5),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        for i in range(r+1,31):
            A[i]=[(u*A[r][j]-v*A[i][j])%5 for u,v in zip(A[i],A[r])]
        r+=1
    assert r==17
    print('Augmented Gram rank',r,'color distributions',len(raw),'balanced profiles',len(expanded))

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    os.chdir(Path(__file__).resolve().parent)
    print(*call(sys.executable,'-B','check.py'),sep='\n')
    audit()
    shapes=call(sys.executable,'-B','profiles.py')
    assert [int(s.split()[0]) for s in shapes]==list(range(29))
    assert shapes[:2]==['0 72222 11111:8 20021:4 20102:4 21200:4 22010:4 30110:8 31001:8 50000:2',
                         '1 54321 02120:2 02201:2 10220:2 11111:8 13100:4 21200:8 22010:8 30110:4 31001:4']
    assert shapes[28]=='28 33333 00212:6 02120:6 11111:12 12002:6 20021:6 21200:6'
    def replay(name,*args):
        exe=Path(name+('.exe' if os.name=='nt' else '')).resolve()
        lines=call(str(exe),*args,'60')
        for line in lines:
            print(name,line,flush=True)
        assert lines and lines[-1].startswith('exhausted ')
        return [s.split() for s in lines]
    assert replay('zero')[-1][1:4]==['3856','212608','94336']
    assert replay('one')[-1][1:8]==['578','107328','4305314','27392','28416','27392','0']
    lines=replay('search','2','27')
    assert len(lines)==26 and all(t[:2]==['exhausted',str(i)] for i,t in enumerate(lines,2))
    assert replay('cycle')[-1][1:4]==['6867360','3250220','16']
    print('All 29 profiles exhausted.')

if __name__=='__main__':main()
