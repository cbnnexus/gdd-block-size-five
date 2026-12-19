# A group divisible design of type 2^115 with block size five

**Theorem.** The graph on 0 through 229 obtained by deleting all pairs
{i,i+115}, 0 <= i < 115, from the complete graph admits a decomposition
into 2,622 copies of K5.

This case appears in A. D. Forbes, [Group divisible designs with block
size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3),
Australasian Journal of Combinatorics 87 (2023), 1-11, Theorem 1.2.
We prove existence for these parameters only.

## Construction

Use zero-based indices and the arrays in the appendix. There are 50 special points
and 180 ordinary ones. First make 120 blocks on the special points
and 252 on the ordinary ones. Arrange the remaining ordinary pairs in
50 parallel classes of 45 fours. Append a different special point to
each class, so it meets every ordinary point exactly once.

### The 50 points

Encode (l,u,v) by 25l+5u+v for l in {0,1} and u,v in Z/5.
Its final label is 90+115l+5u+v. Develop each SMALL row by adding
every vector to the two coordinates simultaneously in both layers.
Within each layer also use the ten lines v=mu+b for m in {0,1}
and b in Z/5. The directed differences from layer 0 to layer 1
in the four rows are exactly the 24 nonzero vectors. Within each
layer, taking both orientations gives exactly the 16 vectors (a,b)
with b nonzero and b unequal to a. The two line slopes account for
the other nonzero differences.

### Ordinary points

Use (i,c,y) with i in {0,1,2,3}, c in Z/5 and y in Z/9.
Its final label is 115(i mod 2)+45 floor(i/2)+9c+y.
At equal c,y the partner layers are 0 with 1 and 2 with 3.

Interpret a CORE entry as 9i+y. For each row use every common c
and every translation of y modulo 9. The first five rows give
225 blocks. Each of the last two gives a parallel class of fours.
For i<j the differences y_j-y_i in the seven rows range once over
Z/9 with zero omitted precisely for partner layers. Within each layer
the smaller circular distances are as follows.

| Layer | Distances |
|---|---|
| 0 | 1,2,3,4 |
| 1 | 2,3 |
| 2 | 1,4 |
| 3 | 2,3 |

Also use the 27 blocks obtained by varying c at fixed i,y for i=1,2,3.

### Fours inside one layer

Read each entry of arrays A,B,C,B for layers i=0,1,2,3 respectively
as 9d+z. For each k=0,1,2 and c in Z/5 make nine fours per layer.
In layer 0 use rows 3k through 3k+2, each with t=0,1,2. In every
other layer use all nine rows with t=k. Substitute

    (i, c+d-S[i], M[i](z+3t)).

For a difference check before applying S,M, translations of columns
and shifts by 3 on z give pair orbits of size 15. Classify a pair
by the lexicographically smaller of the two orientations of

    (z mod 3, z' mod 3, d'-d mod 5, z'-z mod 9).

The nine rows in each array give 54 distinct keys. In A they all
have unequal columns. In B and C they all have unequal z, and within
a single column their circular distances exclude 1,3 in B and 1,2
in C. These are the full required sets, each with 45 times 36
divided by 30 keys. Scaling by M turns the excluded distances into
the ones in the table. This finishes all pairs within layers.

### Fours across layers in distinct columns

For this step only, write an integer a+3b in 0 through 8 as a+bw in
the field of nine elements with w squared equal to -1. Use slopes
s=(0,1,w,1+w). For every field element k and x, every c in Z/5 and
each j=1,2,3,4 form the four with entries

    (i, c+j F[i][x], M[i] PI[i][x+s[i] k])    for i=0,1,2,3.

Only the expression inside PI is computed in the field. Its output
is scaled modulo 9. Any two prescribed y coordinates in two different
layers determine x,k uniquely, since each PI permutes the field labels,
M is invertible, and the slopes differ. At each x the four F entries
are distinct modulo 5. Hence any two distinct prescribed columns
determine j,c uniquely.

For fixed k,j these fours partition the 180 points as c,x vary.
Keep 33 of these classes intact and split the other three as follows.
For k=0,1,2 and j=1 split each class by c into five sets of nine.
Complete each set with the 36 inside-layer fours for that k,c.
Indeed the unused positions in layer i among those inside-layer
fours are exactly

    (i, c+F[i][x], M[i] PI[i][x+s[i] k])    for x=0 through 8.

This last identity is checked directly at c=k=0 for layers 1,2,3,
then shifted by c and by 3k before scaling, since adding s[i] k
inside PI adds 3k modulo 9 to its output in those layers.
For layer 0 each of the three row groups leaves the entire column c.

Thus there are 2+33+15 parallel classes. Take the two CORE classes
first in row order. Then use increasing k, then j, then c for split
classes. Append the special point encoded by the class number 0
through 49 to every four in that class. This gives 120+252+50 times 45 = 2622 blocks.
The disjoint pair counts prove uniqueness of blocks, and every
point occurs 228/4 = 57 times.

## Reproduction

Run `python generate115.py` to write `blocks115.txt`, one block per line.
Run `python test115.py` to check differences, parallel classes and byte
agreement. Run `python verify115.py --test` for a direct count on the
file and tests on deliberately damaged copies. The direct checker
uses no symmetry or generator code.

With Lean 4.9.0 run `lean -s 65536 Design115.lean`. Its embedded recipe
is expanded in Lean. The theorem `schedule115` checks all ordered
pair multiplicities, the row count, sizes and ranges. The second
certificate uses bit y(y-1)/2+x for x<y. Each block mask is the
sum of its ten powers of two. Their bitwise union equals the target
with exactly the partner bits removed, and their sum equals the same
target, so no bit occurs twice. Both checks use `native_decide` and
trust compiled evaluation through Lean.ofReduceBool. The bit
interpretation is justified here in prose. Neither check reads the
external text file.

## Numeric appendix

Each array is given in row order. The single rows M and S use layer order.

    SMALL
     0  8 26 30 37
     8 16 17 25 27
     0  2 33 41 42
     1  5 12 25 33

    CORE
     0  1  4 24 30
     0  2 14 21 33
     0 13 15 25 26
     0 11 17 32 34
     9 18 23 31 34
     0 10 18 28
     0 16 22 27

    A
     9 22 28 36
    10 24 29 37
    11 23 30 41
     9 25 32 42
    10 20 34 43
    11 24 27 44
     9 18 33 43
    10 22 35 44
    11 26 28 39

    B
     0  2 28 42
    15 22 32 37
    10 21 31 44
     5 17 24 30
     3 14 18 25
     4 12 16 36
     7 23 29 33
     9 26 38 43
    11 13 19 35

    C
     0  3 10 42
    11 24 36 41
     6 20 27 31
     8 18 32 37
     7 12 40 44
    19 22 30 43
     2  5 25 39
     1 16 26 29
     4 17 23 33

    PI
     0  1  2  3  4  5  6  7  8
     0  3  6  1  4  7  2  5  8
     1  0  8  4  3  2  7  6  5
     8  1  0  3  2  4  7  6  5

    F
     0  0  0  0  0  0  0  0  0
     2  3  4  4  3  2  1  3  4
     3  1  3  1  2  4  3  1  1
     4  4  2  3  1  3  2  4  3

    M
     1  2  4  2

    S
     0  1  0  1
