# The case of 22 is already known

The journal version of Forbes (2023), Theorem 1.2, pp. 2-3, lists 22
among six possible exceptions with 11 groups. However, see Chi Hung
Alan Ling, [Pairwise Balanced Designs and Related Codes](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content#page=115),
PhD thesis, University of Waterloo (1996), Lemma 88, pp. 101-102.
The first two rows stay fixed as sets under multiplication by 3 modulo
121. Develop each of the next four rows by its five powers. Translate
all 22 rows modulo 121, preserving layers. The script ling.py checks
the 2662 blocks directly. This establishes prior art for existence.

Our 22.txt instead uses the product of two copies of Z/11 and a layer
exchange that negates the second coordinate. We claim no priority or
nonisomorphism. Only the independent review can count the new recipe
as checked. No corresponding explicit hits for 14, 18, 26, 38 or 58
in the indexed thesis text. Superscript searches alone can miss results.

## Reproduction

For our recipe set h=11. Label (layer,i,j) by 121*layer+i+11*j
with i and j modulo 11. Teams are i. Retain all thirteen lines of
22.txt and append the images of lines 5 to 13 under
(layer,i,j) -> (1-layer,i,-j). For every resulting starter add
each of the 121 translations (0,t,u) in the product group.
Within a layer orient differences by i increment in 1..5, across
layers from 0 to 1. For each allowed i increment the j increments
run through all eleven residues once. Therefore each eligible pair
is covered once, since its first endpoint determines a unique shift.
Run python twisted.py 22 blocks22.txt and python check.py 22 blocks22.txt.

For Ling's older design place the following script in ling.py beside
check.py, and run python ling.py.

~~~python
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
~~~
