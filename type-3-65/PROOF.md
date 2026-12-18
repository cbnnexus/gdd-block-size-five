# A group divisible design of type 3^65 with block size five

**Theorem.** There is a partition of 195 points into 65 groups of three
and a family of five-element blocks meeting every pair from different
groups exactly once and every pair from the same group zero times.

The case appears among the possible exceptions in A. D. Forbes,
[Group divisible designs with block size five](https://arxiv.org/html/2202.13911v2),
Theorem 1.2, *Australasian Journal of Combinatorics* 87 (2023), 1–11.
The development below was inspired by the type 3^45 in Theorem 2.1.
We claim only existence for the given parameters.

## Construction

Write A(i) = i and B(i) = 96 + i for indices 0 through 95, doing
index arithmetic modulo 96. Within each layer the groups are the
residue classes modulo 32 on indices. The final group is {192,193,194}.

Let T increment each ordinary index by one, fix 192 and exchange 193
and 194. Let S exchange the layers at every index. Use the rows of
`recipe.txt`, numbered from 1 as follows.

~~~text
 1     0  48  96 144 192
 2   111 179 165 107 180
 3    78  82  97 159 110
 4    27  82  55  69 137
 5    28  86   5  52 165
 6    88  87 108 163 193
 7     0 131 190 100 161
 8     0  39 138 140 147
 9     0 103 125 143 146
10     0   5 114 126 134
11     0  11  97 123 133
12     0  16 118 135 168
13     0  45 105 130 149
~~~

* Take T^j of row 1 for 0 ≤ j < 48.
* Take T^j of each of rows 2 through 13 for 0 ≤ j < 96.
* For each of rows 7 through 13 also apply S first and then take
  all 96 shifts.

This gives 48 + (12 + 7) × 96 = 1,872 blocks. The first row is
stabilized by the shifts 0 and 48 only, as seen from its A points.
For rows 2–5 and 7–13 a stabilizing shift would have order dividing
both 5 and 96, since it acts freely on ordinary points. For row 6,
the two A indices are consecutive, so only the identity fixes the
pair setwise.

## Proof by differences

**Special points.** Each block contains at most one special point.
In row 1 the two opposite points in each layer run through the whole
layer exactly once in 48 shifts, covering every pair involving 192 and
an ordinary point. In row 6 the indices in each layer have opposite
parities. The even shifts therefore cover all ordinary points once
with 193, and the odd shifts do the same with 194.

**Ordinary points.** Within one layer classify an unordered pair by
its circular distance, the smaller of the two differences modulo 96.
Distance 32 is precisely the forbidden one for distinct points.
For an A(i), B(j) pair use the directed difference j − i modulo 96.
Row 1 covers exactly the two within-layer distance-48 classes and
the directed classes 0 and 48, each once. Indeed each A point in
that orbit meets both the matching and the opposite B point.

Every other allowed class has 96 pairs. Within a layer there is a
unique way to order the endpoints so the forward difference lies
between 1 and 47. Between layers the A endpoint always comes first.
Hence shifting a single representative through all 96 positions
covers the class once. It suffices to check the remaining starters.

The following table gives the within-layer distances **in each layer**
and the cross-layer differences **up to sign, both signs present**.
The first line combines rows 2–6, ignoring the special point. Every
other line combines the indicated row with its image under S. For
these lines one simply pools the two lists of within-layer distances
in the printed row and takes circular distances across layers, since
S interchanges the lists and negates the directed differences.

~~~text
Rows    Within each layer                       Cross, both signs
2–6     1 4 13 14 15 23 24 27 28 34 38 41 42 47  14 15 17 19 20 21 28 32 41
7       6 29 30 31 35 37                          2 4 31 35
8       2 7 9 39                                  3 5 12 42 44 45
9       3 18 21 22 40 43                          7 29 46 47
10      5 8 12 20                                 13 18 25 30 33 38
11      10 11 26 36                               1 10 16 26 27 37
12      16 17 33 46                               6 22 23 24 39 40
13      19 25 44 45                               8 9 11 34 36 43
~~~

For detail, the unsymmetrized rows giving the first line have the
following differences, now showing directed residues in full.

~~~text
Row    A                   B                            B minus A
2      -                   1 4 14 15 23 24 27 28 38 42  -
3      4                   13 34 47                     15 19 28 32 77 81
4      13 14 27 28 41 42   -                            14 55 68 82
5      15 23 24 34 38 47   -                            17 41 64 79
6      1                   41                           20 21 75 76
~~~

The within column of the combined table partitions 1 through 47
except 32. The cross column partitions 1 through 47, giving all 94
remaining directed differences after restoring signs. Thus every
allowed pair occurs once and no forbidden pair occurs. A repeated
block would repeat its pairs. Each point meets 192 others, four per
block, so appears 48 times. This proves the theorem.

## Reproduction

With Python 3.9 or later, `python check.py` checks the supplied
`blocks.txt` directly. Each line is one block. `python generate.py`
regenerates that file from `recipe.txt`, in row order with each
swapped orbit immediately following its original. `python test.py`
compares the expansion byte for byte and exercises rejection cases.

With Lean 4.8.0, run `lean -s 65536 Design.lean`. The file embeds the
starters and constructs the blocks. The direct theorem uses
`native_decide` and trusts Lean's compiled evaluation (Lean.ofReduceBool).
A separate finite certificate uses kernel reduction (`by decide`, with
propext). It checks block size, range and team distinctness, then
represents the ordered pair (x,y) by bit 195x + y. The OR of the block
masks equals the required set of ordered pairs. Their arithmetic sum
equals the same number, so no bit occurs twice. Any extra occurrence
would add a strictly positive summand beyond the sum over the support.
This interpretation of the encoded check is given here in prose.
Neither Lean calculation reads the external text files.
