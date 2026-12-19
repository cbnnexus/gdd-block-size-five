"""python -B check.py [file] [41|42]. One binary word per line."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def verify(words, n=42):
    require(n in (41,42) and len(words)==n, 'wrong number of blocks')
    require(all(len(w)==30 and set(w)<=set('01') and w.count('1')==5
                for w in words), 'malformed word')
    require(len(set(words))==n, 'duplicate')
    blocks=[[i for i,b in enumerate(w) if b=='1'] for w in words]
    degree=Counter(x for block in blocks for x in block)
    freq=Counter(pair for block in blocks for pair in combinations(block,2))
    leave=[]
    for pair in combinations(range(30),2):
        require(freq[pair]<=1, 'repeated pair')
        if not freq[pair]:
            leave.append(pair)
    require(len(freq)==10*n and len(leave)==435-10*n,'accounting')
    dist=Counter(sum(a!=b for a,b in zip(u,v)) for u,v in combinations(words,2))
    require(min(dist)>=8, 'short distance')
    require(max(degree.values())<=7,'degree')
    if n==42:
        require(all(degree[x]==7 for x in range(30)),'nonregular')
        require(sorted(x for pair in leave for x in pair)==list(range(30)), 'leave')
    return dict(blocks=n, used=len(freq), distances=dict(dist),
                degrees=dict(Counter(degree.values())), leave=leave)

def damage(words):
    badpair='111110000000000000000000000000'
    if words[0][:3]!='111':  # construct a distinct colliding word
        badpair=next(''.join('1' if i in s else '0' for i in range(30))
                     for s in combinations(range(30),5)
                     if sum(words[0][i]=='1' for i in s) in (2,3,4)
                     and all(sum(w[i]=='1' for i in s)!=5 for w in words))
    for w in (words[:-1],words+[words[0]],words[:-1]+[words[0]],
              words[:-1]+['0'*30],words[:-1]+['x'+words[-1][1:]],
              words[:-1]+[words[-1]+'0'],words[:-1]+[badpair]):
        try: verify(w,len(words))
        except ValueError: continue
        raise RuntimeError('accepted damage')
    print('7 damage tests passed')

if __name__=='__main__':
    f,n=(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 42) if len(sys.argv)>1 else ('bluskov41.txt',41)
    words=Path(f).read_text().splitlines()
    print(verify(words,n))
    damage(words)
