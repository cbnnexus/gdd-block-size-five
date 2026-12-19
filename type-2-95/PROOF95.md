# A group divisible design of type 2^95 with block size five

**Theorem.** The complete graph on 0 through 189 with the pairs
{i,i+95}, 0 <= i < 95, removed decomposes into 1,786 copies of K5.

A. D. Forbes lists this case as a possible exception in
[Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3),
Australasian Journal of Combinatorics 87 (2023), 1-11, Theorem 1.2.
We prove existence for the stated parameters.

## Construction

Set aside 42 special points. Make 84 blocks among them. On the
remaining 148 ordinary points make 148 blocks of size five and
42 parallel classes of fours. Adjoin a different special point
to every class, putting it in every four in that class.

### Special points

Write q=21l+x for l=0,1 and 0 <= x < 21. Point q in this numbering
has final label 74+95l+x. Add all shifts modulo 21 to x in each row,
leaving l unchanged.

    2  5 21 22 29
    0  1  8 23 33
    0 10 15 19 28
    7 21 33 36 38

The smaller circular distances in each layer run once through
1 to 10. The directed differences from layer 0 to layer 1 run
once through 1 to 20. Hence the shifts give precisely the
required pairs on the 42 points.

### Ordinary points

Use (i,x) with i modulo 4 and x modulo 37. Its final label is
95 floor(i/2)+37(i mod 2)+x. Partners have opposite layers and
the same x. Put H={1,10,26}, a multiplicative subgroup modulo 37.

For i=0,1,2,3 take a from (1,5,1,5) and e from (3,2,1,0) respectively.
For each t modulo 37 take one block of five

    {(i,t+ah) for h in H} union {(e,t),(e+1,t)}.

For the fours encode (i,x) temporarily as 37i+x. Use these rows.

    1    36  72  71  21
    2    55  73  52 108
    3    93  22   3  90
    4     1  76 116  45
    5     6  29 115  68
    6    18  63 123  65
    T    36  52  93 111

For each row take all six images (i,x) -> (i+b,hx) for b=0,2
and h in H. Develop each image by all 37 common shifts of x.
The following grouping makes the resolution explicit.

* Form one class from the six images of each of rows 1 to 6
  plus the identity image of T. Shift only the identity images
  of rows 1,2,3 by 1,19,18 respectively inside this first class.
  Translate the entire class by each t modulo 37. This uses the
  same full orbits as before.
* Each of the five other images of T has one point per layer.
  Its 37 translates form a class.

To verify the first class, before the three shifts the 36 fours
use all nonzero positions once in each layer. This can be checked
on just the 24 entries of rows 1 to 6 by taking layer parity
and the least residue in xH. Each parity sees all twelve nonzero
cosets once. The three shifts replace the following positions.

    layer     before                  after
      0       36 21 22  3             0 22  3 21
      1       35 34 18 36 15         36 35  0 18 34
      2       34 19 16               16  0 34
      3       (empty)                (empty)

Thus T fills the remaining positions 36,15,19,0 respectively.

## Difference check

For ordinary pairs in one layer take the circular distance. For
opposite layers take the directed difference from 0 to 2 or 1 to 3,
excluding zero. For adjacent layers take the forward difference
along 0,1,2,3,0. All these signatures have 37 translates because
37 is odd. We need 4 times 18 plus 2 times 36 plus 4 times 37,
or 292 signatures.

For nonzero differences the six maps used above act in sets of six
on signatures. Within a layer they exchange opposite layers and
multiply the distance by H up to sign. On opposite-layer pairs
adding 2 reverses the directed difference. On adjacent pairs it
moves the source layer by 2 without reversing orientation.
Consequently take the least positive representative of plus or
minus dH for within and opposite pairs, and of dH for adjacent pairs.
Distinguish the parity of the source layer, using the smaller layer
for opposite pairs. W, O, A below denote these three cases.

    row   W0    W1     O0        O1    A0          A1
    five  1,9   6      -         5     -           1,18
    1     2     1      -         -     5,11,14,17  -
    2     -     3,5,9  -         -     -           5,9,17
    3     3,5   -      3,5,6,9   -     -           -
    4     -     -      1         3     3,7         7,14
    5     6     -      -         1     2,21        2,21
    6     -     2      -         6,9   1,6         6
    T     -     -      2         2     9,18        3,11

The first line pools the four ordinary five-point starters at t=0.
They are closed under the six maps, and their only zero differences
are the four distinct adjacent pairs between (e,0) and (e+1,0).
The 36 other pair occurrences give the six indicated sets of size
six. Each later line uses one displayed four before taking images.
The W and O columns each partition {1,2,3,5,6,9}. Each A column
partitions {1,2,3,5,6,7,9,11,14,17,18,21}. Thus 48 times 6 plus
4 gives all 292 signatures exactly once.

Number classes from zero, using the 37 translations in order,
then the five other images of T ordered by b and then h (both
increasing). Append special point q to class q. Every special point meets each ordinary point once. The
total is 84+148+42 times 37 = 1786 blocks. Each point meets 188
others and occurs 47 times. Repeated blocks would repeat pairs.

## Reproduction

Run `python generate95.py` to write the schedule, `python test95.py`
to verify differences, class partitions and byte agreement, then
`python verify95.py --test` for a direct check of the file and tests
on damaged copies. The direct checker uses no generator or symmetry.

With Lean 4.9.0 run `lean -s 65536 Design95.lean`. The embedded recipe
is expanded in Lean. The theorem `schedule95` checks all ordered pair
counts, sizes and ranges. The second certificate encodes x<y at
bit y(y-1)/2+x. The union of the block masks equals the target
with precisely the partner bits removed. Their sum equals the same
target, so no bit occurs twice. This last interpretation is in prose.
Both computations use `native_decide` and trust compiled evaluation
through Lean.ofReduceBool. Neither reads the external schedule.
