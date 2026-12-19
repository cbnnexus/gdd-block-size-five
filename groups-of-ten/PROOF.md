# Two 5-GDDs on 27 groups

Index-one 5-GDDs exist for 27 groups of size 10 and for 27 groups of size 50.
Both are listed as possible exceptions in [A. D. Forbes, Australasian Journal of Combinatorics 87 (2023), Theorem 1.2, pp. 2-3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3).
We make no priority claim.

## Size 10

Use points 135l+x, with layer l in {0,1} and x in Z/135. A group consists
of all labels with a specified residue modulo 27. Start with the 15
rows in start27.txt. Append the images of rows 5 through 15 under
(l,x) -> (1-l,109x mod 135). The multiplier is 1 modulo 27 and
-1 modulo 5. To each of the 26 rows apply all 135 translations
(l,x) -> (l,x+t mod 135).

For a pair in one layer, take its circular distance d. For a pair
across layers take x in layer 1 minus x in layer 0, modulo 135.
Directly tabulating the 260 pairs from the 26 rows gives in each
layer the integers 1 through 67 except 27 and 54, once each.
Across layers it gives 1 through 134 except 27,54,81,108, once
each. The calculation is included in generate.py, function starters.

These classes are precisely the eligible pairs modulo translation.
In a layer there is just one orientation with positive increment at most
67. Across layers the order is specified. The first endpoint therefore
determines a unique translation and the difference determines the second
endpoint. Every eligible pair appears once and no other pair appears.
This proves the assertion, including distinctness of blocks.

## Size 50

Use the inflation of Forbes, Lemma 2.1, with factor 5. Each x is replaced
by x+270j for j in Z/5, still grouped by residue modulo 27. For every
block of the original design, sort its five labels x_i increasingly,
starting at i=0. For each a,b in Z/5 use the block with entries
x_i + 270 ((a+bi) mod 5). Two different positions i,k and prescribed
copy numbers j,h force b=(h-j)/(k-i) and a=j-bi in the field of five
elements. Thus every pair from different groups, projected onto its
unique original block, has exactly one lift. A pair from one group
cannot occur, since every lifted block meets five distinct groups.

## Replay

Run Python 3 from this directory.

    python generate.py 27
    python check.py 10 27 blocks10-27.txt
    python check.py 50 27 blocks50-27.txt

The two files use increasing labels in each row, one block per line.
The checker counts every pair directly. Block counts are 3510 and
87750, degrees 65 and 325, eligible pair counts 35100 and 877500,
forbidden pair counts 1215 and 33075, respectively.
