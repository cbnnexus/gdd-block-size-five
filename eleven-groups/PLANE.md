# A 5-GDD of type 58^11

Use the 58 rows in plane.py, each with one player on each of 11 teams.
Label (r,j) by 11r+j. The first 50 rows are points (x,y) over GF(8),
using binary coefficients modulo X^3+X+1, in lexicographic order. Take all
eight points at x=0 and, for each nonzero x, omit y=x^2 and y=X x^2.
The last eight are points (8,m) representing slopes. Partition the rows by
first coordinate. These nine sets have sizes 8,6,6,6,6,6,6,6,8.
For every m,t in GF(8) take the rows on y=mx+t and append (8,m).
Any pair of rows in different sets lies on exactly one such line.
Two finite points determine its slope and intercept, and a slope point
and a finite point determine its intercept.

Each of these lines has size 5, 7 or 9. For m,t both nonzero each equation
a x^2+mx+t=0 for a=1,X has zero or two roots, necessarily nonzero.
The two root sets are disjoint. For m=0,t nonzero there is one root per
equation by bijectivity of squaring, and for t=0,m nonzero one nonzero
root per equation. At m=t=0 nothing is removed.

Inside each of the nine sets place the corresponding fill in plane.py.
On each line place the corresponding grid in that file. Both use the
induced row order. The fills cover each pair on different teams once
including pairs in a single row. The grids cover precisely the pairs
differing in both row and team, once each. Thus the two distinct kinds
of pieces account for disjoint and exhaustive parts of the required pairs.
No teammate pair occurs. There are 18502 blocks and each player occurs 145 times.

To verify the finite calculations run python plane.py followed by
python check.py 58 blocks58.txt. The code is the complete recipe.

## Local recipes and finite proof

The terms "row" and "team" refer to the first and second coordinate
respectively. In a local recipe number the available rows from 0.
In the description below, development by translation takes all shifts,
including zero. The five arrays are given below.

* For a 5-line take all affine functions of the row index over Z/11
  with nonzero slope. Any two prescribed values at distinct indices
  specify a unique function, with nonzero slope exactly when the
  values differ.
* For a 7-line take the seven arrays in seven. A negative value
  omits that row. Apply the three powers of (012)(345) on rows
  with 6 fixed, then translate the team coordinates modulo 11.
  To check the 21 starters before translation, fix any i<j. The
  ten starters containing those rows have the ten nonzero differences
  team(j)-team(i) once each. Translation fills the first coordinate
  of each such ordered pair of team labels freely. The starters
  were found by covering these row-pair and difference requirements
  up to the order-three permutation.
* For a 9-line develop four rows of integers modulo 99 and interpret
  each integer as its residues modulo 9 and 11. The 40 unsigned
  differences are precisely 1 through 49 excluding multiples of 9
  or 11. Translation covers each allowed pair exactly once.
* In the 8-row fill develop four starters modulo 88. The team is
  the residue modulo 11 and the row is the quotient by 11. The
  unsigned differences are precisely 1 through 43 excluding multiples
  of 11. The self-inverse difference 44 is forbidden.
* In the 6-row fill translate all team coordinates modulo 11 after
  forming 18 starters. Three assign a multiple of the list
  (1,4,5,9,3) to the five finite rows. For each of the remaining
  three seeds in fill(6), take the five powers of the map cycling
  0 through 4, fixing row 5 and multiplying teams by 4. Between
  any two rows i<j the ten directed differences exhaust the nonzero
  residues. In each row the five unsigned differences are 1 through 5.
  Thus translation covers all allowed pairs exactly once.

## Numerical data

Read each line of the seven-row array as a list of teams in row order.
The nine-row and eight-row arrays use the integer encodings above.
For the six-row fill the fourth array gives the vector and its three
multipliers, and the fifth gives the three further seeds in (row,team)
coordinates. All entries are decimal.

~~~text
Grid on seven rows
-1 -1 0 1 2 9 3
-1 0 7 -1 3 9 6
-1 0 10 9 -1 4 8
-1 0 3 8 6 -1 4
-1 0 2 10 7 6 -1
0 5 2 -1 -1 1 7
0 1 7 -1 2 4 -1

Grid on nine rows
0 1 3 8 43
0 4 24 34 53
0 6 21 68 82
0 12 25 51 83

Fill on eight rows
0 1 3 7 59
0 5 23 51 68
0 8 21 35 47
0 9 19 57 73

Fill on six rows, first three starters
1 4 5 9 3
2 4 10

Fill on six rows, additional seeds
(0,0) (1,10) (1,3)  (5,8) (5,7)
(0,0) (2,4)  (4,10) (4,5) (4,1)
(0,0) (2,2)  (4,7)  (4,6) (5,3)
~~~

## Verification

For the numerical assertions, test58.py enumerates every pair directly
in each local design, checks the row partition and every pair of rows,
then tests the generated file and negative controls. The totals are

| Kind | Rows | Copies | Blocks per copy | Pairs per copy |
|---|---:|---:|---:|---:|
| Grid | 5 | 7 | 110 | 1100 |
| Grid | 7 | 42 | 231 | 2310 |
| Grid | 9 | 15 | 396 | 3960 |
| Fill | 6 | 7 | 198 | 1980 |
| Fill | 8 | 2 | 352 | 3520 |

Each block contains five distinct teams. The full check gives 185020
eligible pairs hit once, 18183 forbidden pairs hit zero times and
638 distinct labels. Repeated blocks would repeat pairs. Replication
is also forced since a player has 580 eligible partners, four per block.

Run from this directory with Python 3 and its standard library.

~~~text
python plane.py
python check.py 58 blocks58.txt
python test58.py
lean Plane58.lean
~~~

The last line is optional. Lean 4.9.0 computes the design directly,
counts all ordered pairs including the diagonal and proves
Plane58.check58 with native_decide. This trusts compiled evaluation
(propext and Lean.ofReduceBool). It does not read the Python files.
SHA256 for the Python output with LF endings is
4f6f21d87b24482d9fc15ddc65b006f30dc94e5c2893859d56df60ceab6655a2.

## Sources and scope

The case is listed as a possible exception in A. D. Forbes,
[Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf),
Australasian Journal of Combinatorics 87 (2023), Theorem 1.2, pp. 2-3.
The construction proves this single case directly and makes no priority
or resolvability claim.

See Chi Hung Alan Ling, [Pairwise Balanced Designs and Related Codes](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content),
University of Waterloo PhD thesis (1996), Chapter 3. The 8-row fill
uses Lemma 5, the 9-line grid uses Lemma 89 and the 6-row fill uses
the orbit method and first three starters of Lemma 17. For the latter
the three further seeds in plane.py were recomputed by exact cover
after the initial transcription failed a pair check. Use the supplied
seeds to reproduce this design.
