# Groups of ten at 7, 39 and 47 groups

There are index-one 5-GDDs of types 10^7, 10^39 and 10^47. These are
three possible exceptions listed by [Forbes (2023), Theorem 1.2,
pp. 2-3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3).
The proof below gives finite constructions. It makes no priority claim.
Number groups and members from zero. The label of member h of group i
in a design on u groups is i+uh.

## Seven groups

First use sixty points with temporary names 5p+t. Let p index the even
permutations of 0123 in lexicographic order, with a permutation written
as its list of images. Multiply names by composing permutations (apply
the right operand first) and adding t modulo 5. This is A4 x C5.

Group together points whose permutation indices are in the same pair
in this list. In each group assign member numbers in increasing order
of temporary names.

    (0,11) (1,5) (2,7) (3,8) (4,9) (6,10)

These groups are the left cosets of H with indices 0,11. Use the 60
left translates of A and the distinct left translates of F0,F1,F2.

    A    0  5 11 24 41
    F0   0 15 37 47
    F1   0  7 23 30
    F2   0  8 19 38

For an ordered pair (x,y) in a row tabulate inverse(x) times y.
For A,F1,F2 together there are 44 distinct values. F0 gives six other
values, each twice. The union is exactly the 50 elements outside H.
The stabilizer of F0 has order two, while the other stabilizers are
trivial. These small counts can be checked with the multiplication
rule above. Thus each ordered pair from different cosets occurs once
in the distinct translates. Indeed, its first entry specifies the
translating element, and repeated occurrences from the stabilizer
describe the same translated set.

Use one further group of ten. In row h of the following table, for
each entry k/p include all five left translates (5p+t)Fk, for
t=0,...,4, adding member h of the further group to each four.

    1/8   1/2   1/5
    0/0   2/5   2/1
    2/2   2/7   0/1
    2/3   0/4   2/8
    1/6   1/3   1/9
    2/6   2/10  0/8
    2/4   0/5   2/9
    2/0   0/2   2/11
    1/0   1/10  1/7
    1/4   1/1   1/11

In each row the three translated lists of permutation indices at t=0
partition 0 through 11. The shifts therefore partition the sixty points.
Across the ten rows the table uses every distinct translated four
exactly once. This accounts for 60+150=210 blocks and all required pairs.

## Using seven groups to build two larger designs

Choose (m,s)=(5,9) or (6,11), and put u=6m+s. Use m clusters of six
groups each, followed by s special groups. Call the first special group S.

1. In each cluster use the seven-group design above with S as its
   last group. This covers internal pairs between the six groups and
   all pairs between that cluster and S. No block uses two members of S.
2. Put a design on the s special groups including S, as described below.
3. Between clusters use a resolvable 4-GDD of type 60^m, constructed
   below. This means that fours cover pairs between clusters exactly
   once, and the fours split into classes each partitioning all 60m
   ordinary points. There are 20(m-1)=10(s-1) classes. Assign each class
   a different point of the special groups other than S, appending that
   point to all its fours.

The third step covers precisely the remaining pairs. In particular
each assigned special point meets every ordinary point once. The counts
are 5*210+360+80*75=7410 and 6*210+550+100*90=10810.

## Special groups

For nine use the rows below, then their images under the layer exchange
45l+x -> 45(1-l)+(19x mod 45). For each of these eight rows develop
all 45 common shifts of x in Z/45, keeping layers fixed.

    0 14 66 69 76
    0 49 73 74 89
    0  3 46 60 68
    0 48 50 61 67

For eleven use [Ling (1996), Lemma 18, printed p. 72](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content#page=86).
In the encoding 55l+11y+z, use each of these rows with the 55 maps
(l,y,z) -> (l,y+a mod 5,4^a z+b mod 11), for 0<=a<5, 0<=b<11.

    0 61 62 74  80
    0 73 76 83  92
    0 67 79 81 107
    0 17 64 84  98
    0 21 30 56  59
    0  3 18 57  63
    0  2 28 87  95
    0  1 32 71 101
    0  5 14 29  94
    0  7 23 49  97

For each fill the group of x is x mod s, and its member is floor(x/s).
These small fills can be verified directly by counting each pair.

## Parallel classes between clusters

First construct classes for clusters of twelve. A point is (i,x) where
i is the cluster and 0<=x<12. In both recipes use the field of four
elements with addition XOR and nonzero elements 1,2,3 representing
successive powers of a generator w (w^2=w+1). Write log for the
corresponding exponents 0,1,2. Write x=v+4h with v in this field and
h modulo 3.

### Five clusters

For each a,b in the field take one class. For each j=0,...,4 and
k=0,1,2 take a four on the clusters i other than j, in increasing order.
Define L_i=a+i*b for i<4, L_4=b. Take v equal to L_i plus the rank
of j in the increasing list excluding i. Take h=k+log(d_ij), where
d_ij=i+j in the field if i,j<4, and d_ij=1 otherwise.

At fixed i the four possible omissions give all four v, and k gives all
h. For any two clusters the three possible omissions give three different
ratios of the corresponding d values. For finite i and i' this follows
by cross multiplication, with the ratio 1 at omission 4. With one
cluster 4 it follows from the three nonzero field differences. Thus
two prescribed h values determine the omission and k. Two prescribed v
values then determine a,b by independence of the two linear forms.

### Six clusters

Take one class per t=0,...,4 and r in the field. Read the following
table in order. For each line and p=0,1,2 take one four.

    clusters    x values
    1 2 3 4     0 1 2 8
    1 2 3 4     3 8 8 3
    0 2 3 5     1 6 9 0
    0 2 3 5     2 3 7 1
    0 1 4 5     0 2 5 10
    0 1 4 5     3 9 10 3

Replace i<5 by i+t modulo 5, fixing 5. Replace h by H=h+p modulo 3
and v by v+r*w^(-H). For any given cluster the four starting v
values are distinct, so varying p gives a partition.

For two finite clusters order them so the second minus the first
modulo 5 is 1 or 2. When 5 is present put it second. This gives
three types. For each type the table has twelve pairs. In each type
the ordered differences

    (h2-h1 mod 3, v2 + v1*w^(h1-h2))

run through all 3*4 values once. These differences are invariant under
the rule above. Thus any target pair fixes its table occurrence and
then determines t,p,r uniquely. This verifies coverage.

### Enlarge from twelve to sixty

For each class, use five classes indexed by b modulo 5. In each four
replace its j-th point (i,x), starting at j=0, by point
5x+(a+jb mod 5) of cluster i, taking all five a. For fixed b this
partitions all copies. A pair of copies in distinct positions determines
a and b uniquely over the field of five elements.

In cluster i temporary point y now denotes group 6i+(y mod 6),
member floor(y/6). Assign special points in member order, then group
order skipping S, to the classes, taking t then r (or a then b for
five clusters), then the enlargement index, last index fastest.
This completely specifies the schedules in seven.py and combine.py.
