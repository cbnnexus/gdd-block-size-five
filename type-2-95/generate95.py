"""Construct the schedule for 95 pairs. Python 3, no dependencies."""
from pathlib import Path

SMALL = [[2,5,21,22,29], [0,1,8,23,33], [0,10,15,19,28], [7,21,33,36,38]]
ROWS = [[36,72,71,21], [55,73,52,108], [93,22,3,90],
        [1,76,116,45], [6,29,115,68], [18,63,123,65]]
T = [36,52,93,111]
H = [1,10,26]
SHIFTS = [1,19,18,0,0,0]

def sp(i):
    return 74+i%21+95*(i//21)

def point(i,x):
    return (i%4//2)*95+(i%2)*37+x%37

def small():
    for r in SMALL:
        for j in range(21):
            yield [sp(21*(x//21)+(x+j)%21) for x in r]

def internal():
    for i in range(4):
        a = [1,5][i%2]
        e = [3,2,1,0][i]
        for j in range(37):
            yield [point(i,j+h*a) for h in H]+[point(e,j),point(e+1,j)]

def family(row,offset=0):
    """Apply the correction only to the identity image."""
    for i in (0,2):
        for h in H:
            s=offset if i==0 and h==1 else 0
            yield [(x//37+i)%4*37+(h*x+s)%37 for x in row]

def shift(row,t):
    return [point(x//37,x+t) for x in row]

def rounds():
    """Partition the ordinary points once per special point."""
    base=[w for r,s in zip(ROWS,SHIFTS) for w in family(r,s)]+[T]
    for t in range(37):
        yield [shift(r,t) for r in base]
    for r in list(family(T))[1:]:
        yield [shift(r,t) for t in range(37)]

def design():
    """Yield the complete blocks with final labels."""
    yield from small()
    yield from internal()
    for i,g in enumerate(rounds()):
        for r in g:
            yield r+[sp(i)]

if __name__=="__main__":
    data="".join(" ".join(map(str,sorted(b)))+"\n" for b in design())
    Path(__file__).with_name("blocks95.txt").write_bytes(data.encode("ascii"))
