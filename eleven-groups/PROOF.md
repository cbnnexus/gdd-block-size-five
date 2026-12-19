# Two group divisible designs on eleven groups

**Theorem.** Index-one 5-GDDs of types 14^11 and 18^11 exist.

These are two of the possible exceptions in Theorem 1.2 of A. D. Forbes,
[Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf),
*Australasian Journal of Combinatorics* 87 (2023), 1–11, pp. 2–3.
The argument below proves existence directly. It makes no claim about
priority, resolvability or the other cases.

## Construction

For g = 14 or 18 put n = 11g/2. Use two copies A and B of the integers
modulo n, writing A(i) as i and B(i) as n+i for 0 ≤ i < n. Take the
eleven residue classes of labels modulo 11 as groups. Each contains
n/11 points from each layer, hence g points.

Use the rows of `14.txt` or `18.txt` respectively. First take all rows
as written. Append the images of rows **5 through the end** under the
layer exchange A(i) ↔ B(i). For each of the resulting g rows take all
n translations, adding the same t modulo n to each index while keeping
its layer. This gives the blocks, each of size five.

## Proof

Within either layer label a pair by its circular distance, the smaller of
the two differences modulo n. Across layers label A(i),B(j) by j−i modulo
n. In each case divisibility by 11 characterizes a forbidden pair.

For a pair within one layer there is a unique orientation giving forward
difference between 1 and (n−1)/2 because n is odd. Across layers orient
from A to B. Thus one occurrence of an allowed difference covers all n
pairs of its class exactly once under translation. The first endpoint
fixes the translation uniquely and the difference fixes the second.
A shift stabilizing a row would have order dividing both n and 5 since
the shift acts freely on points. Neither 77 nor 99 is divisible by 5.

The following is the full difference calculation before translation.
The first line in each table combines rows 1–4. Each later line combines
one row with its layer exchange. W lists distances occurring once in A
and once in B. Each entry d of X denotes two occurrences across layers,
one of d and one of n−d. All lists include multiplicity.

~~~text
g=14, n=77
Rows    W                          X
1–4     1,3,5,6,8,9,15,31,32       8,14,16,17,21,23,24,29,31,32,37
5       2,10,12,28,37,38           1,3,13,36
6       4,20,24,26,27,30           12,15,35,38
7       7,14,21,25                 2,5,6,19,20,27
8       13,16,29,34                4,9,18,25,30,34
9       17,18,19,23,35,36          7,10,26,28

g=18, n=99
Rows    W                          X
1–4     7,16,18,20,25,27,34,38,41  2,9,14,16,20,27,29,32,36,45,47
5       1,5,6,46,47,48             17,18,23,30
6       2,8,10,19,21,29            21,40,42,49
7       3,12,15,24                 5,7,10,19,31,34
8       4,28,31,35,36,40           8,12,28,43
9       9,14,42,43                 3,6,37,39,46,48
10      13,17,30,32,37,45          4,13,26,41
11      23,26,39,49                1,15,24,25,35,38
~~~

For example, at size 14 row 5 contains A(0) and the four B indices
1, 3, 13 and 41. The six B distances are 2, 12, 37, 10, 38 and 28.
Exchanging layers gives those same distances in A and negates the four
cross differences. For rows 1–4 the two layers and both signs are
counted directly without exchange.

In each table each column partitions 1 through (n−1)/2 with multiples of
11 removed. Therefore every eligible pair occurs exactly once and no
teammates meet. A repeated block would repeat its pairs. Each point
meets 10g others, four at a time, giving replication 5g/2.

| g | Points | Blocks | Replication | Eligible pairs | Teammate pairs |
|---|---:|---:|---:|---:|---:|
| 14 | 154 | 1,078 | 35 | 10,780 | 1,001 |
| 18 | 198 | 1,782 | 45 | 17,820 | 1,683 |

## Reproduction

Use Python 3 and its standard library from this directory. The text
files use five decimal integers per line, single spaces and LF endings.
The generator checks the starter differences and writes the full blocks.
The checker counts pairs on those blocks directly.

~~~text
python generate.py 14 blocks14.txt
python check.py 14 blocks14.txt
python generate.py 18 blocks18.txt
python check.py 18 blocks18.txt
python test.py
~~~

The optional command `lean Design.lean` with Lean 4.9.0 checks the
embedded rows by compiled evaluation. The theorem `Eleven.existence`
uses `native_decide` and depends on `Lean.ofReduceBool`. This computation
trusts Lean's compiler. It reads neither the recipes nor the expanded files.
