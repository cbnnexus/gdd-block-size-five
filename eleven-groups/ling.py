"""Recompute the older design in Ling (1996), Lemma 88.
Arguments of B() are layer-1 indices, other numbers are in layer 0.
"""
from check import check

def B(*coords):
    return [121+i for i in coords]

fixed=[[1,3,9,27,81],B(16,48,23,69,86)]
seeds=[[0,1,5,21,*B(2)],[0,10,*B(4,5,53)],
       [0,19,*B(75,87,105)],[0,17,*B(30,49,91)]]
def transform(b,k,t):
    return [121*(x//121)+(x*k+t)%121 for x in b]

if __name__=="__main__":
    base=fixed+[transform(b,3**i,0) for b in seeds for i in range(5)]
    check(22,''.join(' '.join(map(str,transform(b,1,t)))+'\n'
                     for b in base for t in range(121)).encode())
