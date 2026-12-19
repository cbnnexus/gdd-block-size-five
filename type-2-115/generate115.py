"""Construct the schedule for 115 pairs. Python 3, no dependencies."""
from pathlib import Path

CORE = [[0,1,4,24,30], [0,2,14,21,33], [0,13,15,25,26],
        [0,11,17,32,34], [9,18,23,31,34], [0,10,18,28], [0,16,22,27]]
SMALL = [[0,8,26,30,37],[8,16,17,25,27],[0,2,33,41,42],[1,5,12,25,33]]
A = [[9,22,28,36],[10,24,29,37],[11,23,30,41],[9,25,32,42],[10,20,34,43],[11,24,27,44],[9,18,33,43],[10,22,35,44],[11,26,28,39]]
B = [[0,2,28,42],[15,22,32,37],[10,21,31,44],[5,17,24,30],[3,14,18,25],[4,12,16,36],[7,23,29,33],[9,26,38,43],[11,13,19,35]]
C = [[0,3,10,42],[11,24,36,41],[6,20,27,31],[8,18,32,37],[7,12,40,44],[19,22,30,43],[2,5,25,39],[1,16,26,29],[4,17,23,33]]
PI = [list(range(9)), [0,3,6,1,4,7,2,5,8], [1,0,8,4,3,2,7,6,5], [8,1,0,3,2,4,7,6,5]]
F = [[0]*9, [2,3,4,4,3,2,1,3,4], [3,1,3,1,2,4,3,1,1], [4,4,2,3,1,3,2,4,3]]
M = [1,2,4,2]
S = [0,1,0,1]


def point(i,c,y):
    return 115*(i%2)+45*(i//2)+9*(c%5)+y%9


def special(x):
    return 90+115*(x//25)+x%25

def small():
    for r in SMALL:
        for u in range(5):
            for v in range(5):
                yield [special(25*(x//25)+5*((x//5+u)%5)+(x+v)%5) for x in r]
    for i in range(2):
        for m in range(2):
            for v in range(5):
                yield [special(25*i+5*u+(m*u+v)%5) for u in range(5)]

def internal():
    for r in CORE[:5]:
        for c in range(5):
            for t in range(9):
                yield [point(x//9,c,x+t) for x in r]
    for i in (1,2,3):
        for y in range(9):
            yield [point(i,c,y) for c in range(5)]

def field(x,k,i):
    # x and k use low trit + high trit times w, w^2 = -1.
    a,b=k%3,k//3
    u,v=[(0,0),(a,b),(-b,a),(a-b,a+b)][i]
    return (x+u)%3+3*((x//3+v)%3)

def trans(k,j,c):
    for x in range(9):
        yield [point(i,c+j*F[i][x],M[i]*PI[i][field(x,k,i)]) for i in range(4)]

def inside(k, c):
    """Use nine fours in each layer and leave one position at each y."""
    for i, rows in enumerate([A[3*k:3*k+3], B, C, B]):
        for r in rows:
            for t in (range(3) if i == 0 else [k]):
                yield [point(i, c + x//9 - S[i], M[i] * (x%9 + 3*t)) for x in r]


def rounds():
    """Partition the ordinary points once per special point."""
    for r in CORE[5:]:
        yield [[point(x//9, c, x+t) for x in r] for c in range(5) for t in range(9)]
    for k in range(9):
        for j in range(1, 5):
            if k < 3 and j == 1:
                for c in range(5):
                    yield list(trans(k, j, c)) + list(inside(k, c))
            else:
                yield [r for c in range(5) for r in trans(k, j, c)]


def design():
    """Yield the complete blocks with final labels."""
    yield from small()
    yield from internal()
    for h,g in enumerate(rounds()):
        for r in g:
            yield r+[special(h)]

if __name__=="__main__":
    data="".join(" ".join(map(str,sorted(b)))+"\n" for b in design())
    Path(__file__).with_name("blocks115.txt").write_bytes(data.encode("ascii"))
