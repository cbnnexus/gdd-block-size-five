"""A4 x C5 on sixty points, with ten further points for classes of fours."""
from itertools import permutations, combinations

P = [p for p in permutations(range(4)) if sum(x>y for x,y in combinations(p,2))%2 == 0]
F = [[0,15,37,47], [0,7,23,30], [0,8,19,38]]
A = [0,5,11,24,41]
# Each entry is (index in F, index in P), developed by all five shifts.
CLASSES = [
    [(1,8),(1,2),(1,5)],
    [(0,0),(2,5),(2,1)],
    [(2,2),(2,7),(0,1)],
    [(2,3),(0,4),(2,8)],
    [(1,6),(1,3),(1,9)],
    [(2,6),(2,10),(0,8)],
    [(2,4),(0,5),(2,9)],
    [(2,0),(0,2),(2,11)],
    [(1,0),(1,10),(1,7)],
    [(1,4),(1,1),(1,11)],
]

def mul(x,y):
    a,b = P[x//5],P[y//5]
    return 5*P.index(tuple(a[t] for t in b))+(x+y)%5

def build7():
    H = [*range(5),*range(55,60)]
    cosets = sorted({tuple(sorted(mul(x,y) for y in H)) for x in range(60)})
    label = {x:i+7*j for i,c in enumerate(cosets) for j,x in enumerate(c)}
    blocks = [sorted(label[mul(x,y)] for y in A) for x in range(60)]
    for i,C in enumerate(CLASSES):
        for k,p in C:
            for t in range(5):
                blocks.append(sorted([label[mul(5*p+t,y)] for y in F[k]]+[6+7*i]))
    return blocks

if __name__=='__main__':
    from generate import write
    write('blocks10-7.txt',build7())
