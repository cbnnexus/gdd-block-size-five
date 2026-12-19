"""Enumerate possible counts of each type of five-set under the mod 5 relation."""

from fractions import Fraction
from itertools import combinations_with_replacement,product
from math import prod

def pats(p):
    return [tuple(a.count(i) for i in range(p)) for a in combinations_with_replacement(range(p),5) if sum(a)%p==0]

def counts(p):
    for a in combinations_with_replacement(range(p),15):
        if sum(a)%p==0 and sum(x*x for x in a)%p==0:
            n=tuple(a.count(i) for i in range(p))
            if max(n)<15 and n==max(tuple(n[(s*i+t)%p] for i in range(p)) for s in range(1,p) for t in range(p)):
                yield n

def local(P,x,rem):
    rows=[a for a in P if a[x]]
    out=[]
    def rec(j,k,target):
        if k==0:
            yield tuple(out)
            return
        for m in range(j,len(rows)):
            a=rows[m]
            if all(t>=v for t,v in zip(target,a)):
                out.append(a)
                yield from rec(m,k-1,tuple(t-v for t,v in zip(target,a)))
                out.pop()
    return list(rec(0,7,rem))

def solve(n):
    P=[a for a in pats(5) if all(t<=v for t,v in zip(a,n))]
    # Ordered point pairs, keeping only i<=j since symmetric
    C=list(combinations_with_replacement(range(5),2))
    A=[[a[i]*(a[j]-(i==j)) for a in P]+[4*n[i]*(n[j]-(i==j))] for i,j in C]
    w=len(P)
    bound=[min(r[-1]//r[k] for r in A if r[k]) for k in range(w)]
    # eliminate variables with the largest upper bound first
    piv=[]
    free=[]
    A=[list(map(Fraction,r)) for r in A]
    for k in sorted(range(w),key=lambda i:-bound[i]):
        t=len(piv)
        j=next((i for i in range(t,len(A)) if A[i][k]),None)
        if j is None:
            free.append(k)
            continue
        piv.append(k)
        A[t],A[j]=A[j],A[t]
        A[t]=[x/A[t][k] for x in A[t]]
        for i in range(len(A)):
            if i!=t and A[i][k]:
                A[i]=[x-y*A[i][k] for x,y in zip(A[i],A[t])]
    if any(r[-1] for r in A[len(piv):]):return
    eq=[]
    for k,r in zip(piv,A):
        scale=prod(v.denominator for v in r)
        eq.append((k,int(r[-1]*scale),scale,[(j,int(r[j]*scale)) for j in free if r[j]]))
    x=[0]*w
    for values in product(*(range(bound[k]+1) for k in free)):
        for k,v in zip(free,values):x[k]=v
        for k,b,s,c in eq:
            v=b-sum(a*x[j] for j,a in c)
            if v<0 or v%s:break
            x[k]=v//s
        else:
            assert sum(x)==42
            yield {p:t for p,t in zip(P,x) if t}

def canon(S):
    return min(tuple(sorted((tuple(a[(s*i+t)%5] for i in range(5)),b) for a,b in S.items()))
               for s in range(1,5) for t in range(5))
def cases():
    for n in counts(5):
        for z in sorted(set(canon(S) if n==(3,)*5 else tuple(sorted(S.items())) for S in solve(n))):
            yield n,dict(z)
if __name__=='__main__':
    assert len(list(counts(5))) == 11
    assert [len(list(solve(n))) for n in counts(5)] == [0,0,0,0,0,1,0,0,0,1,217]
    assert len(list(cases())) == 29
    with open('profiles.txt','w') as f:
        for i,(n,S) in enumerate(cases()):
            if i >= 2:
                assert n==(3,)*5 and all(a==(1,)*5 or (sorted(a) in ([0,0,1,1,3],[0,0,1,2,2]) and v<=6) for a,v in S.items())
            print(i,''.join(map(str,n)),' '.join(''.join(map(str,a))+':'+str(t) for a,t in S.items()))
            print(i,*n,len(S),file=f)
            for a,t in S.items():print(*a,t,file=f)
            for x in range(5):
                D=[z for z in local(list(S),x,tuple(2*v+5*(j==x) for j,v in enumerate(n))) if all(z.count(a)<=t for a,t in S.items())]
                if (i==0 and x>0) or (i==1 and x==4) or i==28:
                    assert len(D)==1 and D[0].count((1,)*5)==(4 if i==1 else 2)
                print(len(D),file=f)
                for z in D:print(*(z.count(a) for a in S),file=f)

