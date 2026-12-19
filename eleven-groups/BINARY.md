# Six seeds and a small fill for type 38^11

**Theorem.** There exists an index-one 5-GDD of type 38^11.

## Points and blocks

Index the teams by integers t modulo 11. Each has 32 ordinary points
(t,p,v) and six extra points [t,h,p]. Here p is a bit, h is 0, 1 or 2,
and v is a four-bit integer. All binary additions below are XOR.
The ordinary and extra labels in the expanded file are respectively
11(16p+v)+t and 11(32+2h+p)+t.

For the short input only, encode (t,p,v) as 32t+16p+v. In rows 4, 5, 6
the placeholder -1 denotes [0,h,0] with h = 0, 1, 2 respectively.
These are the six rows of `38.txt`.

~~~text
46 141 171 295 111
35 134 172 296 97
0 310 60 144 123
-1 32 329 148 244
-1 32 330 147 242
-1 32 231 153 344
~~~

Append a fifth bit above the four bits of v to make the weight even.
Rotate this word left cyclically one place, sending bit i to bit i+1
modulo 5, then keep the low four bits. Call the result R(v).
The discarded bit is recoverable by parity, so R is linear and R^5 is
the identity. Let S send (t,p,v) to (4t,p,R(v)) and [t,h,p] to [4t,h,p].
Use rows 1 and 2 once each, then the five powers of S (starting at zero)
on each of rows 3 through 6. This gives 22 starters.

For every starter take all 352 translations, with a modulo 11, b a bit,
c a four-bit word, in that order with c changing fastest.

~~~text
(t,p,v)  -> (t+a, p XOR b, v XOR c)
[t,h,p]  -> [t+a, h, p XOR b]
~~~

Finally place the six-row fill of [PLANE.md](PLANE.md) on the extra points,
with local row 2h+p and team t. This recipe is reproduced below.

## Pair proof

For two ordinary points on different teams take the team difference
up to sign, the XOR of their p bits, and the XOR of their v words.
These classify unordered pairs under translation. Orient the points
so their team increment is in 1 through 5. Matching the first endpoint
fixes the translation, and matching the differences fixes the second
endpoint. Thus a single occurrence supplies every pair in that class once.

For the finite calculation, choose k in 0 through 4 so that multiplying
the team difference by 4^k gives 1 or -1 modulo 11. This k is unique
because the powers of 4 are 1,4,5,9,3. For XORs b and c, put
D = 16b + R^k(c). This is constant on a five-cycle of difference classes
under S. Each D corresponds to exactly five classes, one for each
unsigned team difference. The complete calculation on the seeds is

~~~text
Row   D for ordinary pairs
 1    2,6                       each five times
 2    7,10                      each five times
 3    1,4,8,11,14,15,16,23,24,28
 4    0,5,21,25,27,31
 5    3,9,17,20,22,26
 6    12,13,18,19,29,30
~~~

The first two seeds are each fixed as a set by S, so each of their
two D values already occurs with all five team differences. For
the other seeds the five images supply those differences. The table
partitions 0 through 31, accounting for all 160 ordinary classes.

For a mixed pair orient from extra to ordinary. Its class is given by h,
the directed team increment and the XOR of the p bits. The ordinary
point determines the translation uniquely. In each mixed seed and
for each bit p, the two ordinary team values are one each from
{1,4,5,9,3} and its negative modulo 11. Thus the five images give
all ten nonzero increments for each h,p, exhausting the 60 classes.
Each starter uses distinct teams and contains at most one extra point.

## The remaining 198 blocks

Write (i,t) for local row and team. First take three starters with
one point in each row i from 0 to 4, team m times 4^i modulo 11 for
m = 2,4,10 respectively. Add the five images, including the original,
of each row below under the permutation cycling rows 0 to 4, fixing
row 5 and multiplying teams by 4.

~~~text
(0,0) (1,10) (1,3)  (5,8) (5,7)
(0,0) (2,4)  (4,10) (4,5) (4,1)
(0,0) (2,2)  (4,7)  (4,6) (5,3)
~~~

Translate the 18 starters by all 11 team shifts. The five unsigned
differences in each row and ten nonzero directed differences between
each two rows occur once before translation. These blocks therefore
cover exactly the required extra-extra pairs. This fill adapts Ling,
Chapter 3, Lemma 17, as detailed in [PLANE.md](PLANE.md).

There are 22 times 352 plus 198 = 7,942 blocks. Each of the 418 points
has 380 eligible partners, so occurs 95 times. Repeating a block would
repeat a pair.

## Verification

Run `python binary.py` and `python check.py 38 blocks38.txt` with Python
3.10 or later. The first program checks all 220 differences before
translation and uses `plane.py` for the last 198 blocks. The second counts
all 79,420 eligible and 7,733 forbidden pairs on the final list.

The search used the table above as an exact cover on 32 integers. For
each of 19,335 distinct sets of six D values from mixed rows, it stored
one example. After choosing the first three seeds it tried two compatible
mixed rows and looked up the complement to obtain the last. The proof
requires only the displayed data.
