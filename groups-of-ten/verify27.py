"""Rebuild from CRT coordinates. Recover the affine parameters of each lift."""
from check import read, require, check
from itertools import product
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

def fingerprint(g):
    path=f'blocks{g}-27.txt'
    print(path,sha256(Path(path).read_bytes()).hexdigest())
    schedule=read(path)
    print(check(g,27,schedule))
    return {tuple(sorted(b)) for b in schedule}

def main():
    small=fingerprint(10)
    labels={(x//135,x%27,x%5):x for x in range(270)}
    rebuilt=set()
    for k,B in enumerate(read('start27.txt')):
        for s,t,h in product(range(1+(k>=4)),range(27),range(5)):
            rebuilt.add(tuple(sorted(labels[x//135^s,(x+t)%27,((-1)**s*x+h)%5] for x in B)))
    require(rebuilt==small,'CRT regeneration')
    print('All 3510 rows agree with the CRT construction')
    lifted=defaultdict(set)
    for row in fingerprint(50):
        pairs=sorted((x%270,x//270) for x in row)
        key=tuple(x for x,y in pairs)
        a=pairs[0][1]
        b=(pairs[1][1]-a)%5
        require(all(y==(a+i*b)%5 for i,(x,y) in enumerate(pairs)),'wrong lift')
        lifted[key].add((a,b))
    require(lifted.keys()==small,'projection')
    require(all(len(v)==25 for v in lifted.values()),'missing lift')
    print('All 3510 projections have all 25 prescribed lifts')

if __name__=='__main__': main()
