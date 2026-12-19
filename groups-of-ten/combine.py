"""Assemble the larger schedules. Coordinates are zero-based."""
from itertools import product
from seven import build7
from generate import write

def fill9():
    rows=[[0,14,66,69,76],[0,49,73,74,89],[0,3,46,60,68],[0,48,50,61,67]]
    for row in rows:
        for s,t in product(range(2),range(45)):
            yield [45*(x//45^s)+(x*(19 if s else 1)+t)%45 for x in row]

def fill11():
    # Ling, Pairwise Balanced Designs and Related Codes, Lemma 18, p. 72.
    rows=[
        [0, 61, 62, 74, 80],
        [0, 73, 76, 83, 92],
        [0, 67, 79, 81, 107],
        [0, 17, 64, 84, 98],
        [0, 21, 30, 56, 59],
        [0, 3, 18, 57, 63],
        [0, 2, 28, 87, 95],
        [0, 1, 32, 71, 101],
        [0, 5, 14, 29, 94],
        [0, 7, 23, 49, 97],
    ]
    for row in rows:
        for s,t in product(range(5),range(11)):
            yield [55*(x//55)+11*((x//11+s)%5)+(x%11*4**s+t)%11 for x in row]

def scale(a,b):
    if a*b==0:return 0
    return 1+(a+b-2)%3

def five():
    for a,b in product(range(4),repeat=2):
        C=[]
        for j,k in product(range(5),range(3)):
            row=[]
            for i in range(5):
                if i==j:continue
                f=b if i==4 else a^scale(i,b)
                d=1 if 4 in (i,j) else i^j
                x=f^(j if j<i else j-1)
                row.append((i,x+4*((k+d-1)%3)))
            C.append(row)
        yield C

def six():
    rows=[[0,1,2,8],[3,8,8,3],[1,6,9,0],[2,3,7,1],[0,2,5,10],[3,9,10,3]]
    groups=[[1,2,3,4],[0,2,3,5],[0,1,4,5]]
    for t,r in product(range(5),range(4)):
        C=[]
        for j,row in enumerate(rows):
            for p in range(3):
                B=[]
                for i,x in zip(groups[j//2],row):
                    y=(x%4)^scale(r,1+(-p-x//4)%3)
                    B.append(((i+t)%5 if i<5 else 5,y+4*((x//4+p)%3)))
                C.append(B)
        yield C

def classes(m):
    for C in (five if m==5 else six)():
        for b in range(5):
            yield [[60*i+5*x+(a+j*b)%5 for j,(i,x) in enumerate(B)] for B in C for a in range(5)]

def build(u):
    m={39:5,47:6}[u]
    s=u-6*m
    def ordinary(x):
        i,r=divmod(x,60)
        return 6*i+r%6+u*(r//6)
    def special(x):
        return 6*m+x%s+u*(x//s)
    def local(i,x):
        return (6*m if x%7==6 else 6*i+x%7)+u*(x//7)
    for i in range(m):
        for B in build7():
            yield sorted(local(i,x) for x in B)
    for B in (fill9 if s==9 else fill11)():
        yield sorted(map(special,B))
    for j,C in enumerate(classes(m)):
        for B in C:
            yield sorted([ordinary(x) for x in B]+[special(1+j//(s-1)*s+j%(s-1))])

if __name__=='__main__':
    for u in [39,47]:
        write(f'blocks10-{u}.txt',build(u))

