# A 5-GDD of type $14^{15}$

**Theorem.** There is a partition of 210 points into fifteen groups of fourteen and a collection of 2,058 five-element blocks in which each pair from different groups occurs once and each pair within a group occurs zero times.

This is a single finite construction. [A. D. Forbes, Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3), *Australasian Journal of Combinatorics* 87(1) (2023), 1-11, lists this type among the possible exceptions in Theorem 1.2. We make no claim of priority.

## The points

Use the alternating group $A_5$ on the letters 0 through 4. Write permutations as strings of images in order and compose from right to left. Put
$$h=(0\,1)(2\,3),\quad k=(0\,2)(1\,3),\quad H=\{1,h\},\quad V=\{1,h,k,hk\}.$$
Here $V$ is a Klein four-group. A point is a pair $(pH,b)$ with $p\in A_5$ and $b\in\mathbb Z_7$. Its group is $pV$. Thus there are $60/4=15$ groups, each with two cosets of $H$ and seven choices of $b$.

Take the lexicographically smaller of $p,ph$ as the representative of $pH$. Equivalently its first two images are increasing. In lexicographic order the representatives $R_0,\ldots,R_{29}$ are

~~~text
01234 01342 01423 02143 02314 02431 03124 03241 03412 04132
04213 04321 12034 12340 12403 13042 13204 13420 14023 14230
14302 23014 23140 23401 24031 24103 24310 34012 34120 34201
~~~

Use **internal number** $7i+b$ for $(R_iH,b)$. The other coset in its group has representative $\min(R_i k,R_i kh)$. In particular, internal point 0 belongs to the group with indices 0 and 21.

## Eight starters

An element $(a,z)$ of $A_5\times\mathbb Z_7$ takes $(pH,b)$ to $(apH,b+z)$. Apply all 420 elements to each row below and keep the distinct images of that row as sets. Entries use internal numbers.

| Starter | Distinct images | Images containing 0 |
|---|---:|---:|
| 0 56 98 182 203 | 42 | 1 |
| 0 21 105 168 196 | 42 | 1 |
| 0 35 126 154 189 | 84 | 2 |
| 0 7 16 50 120 | 210 | 5 |
| 0 8 34 46 49 | 420 | 10 |
| 0 23 96 138 206 | 420 | 10 |
| 0 29 81 89 192 | 420 | 10 |
| 0 37 103 141 200 | 420 | 10 |

## Proof by the blocks through 0

The action is transitive on points and permutes the groups. It suffices to check the pairs containing 0. For a starter entry $x=7i+b$, exactly two elements send it to 0. They are
$$(R_i^{-1},-b),\qquad (hR_i^{-1},-b).$$
Indeed the first coordinate must multiply $R_i$ into $H$ and the shift is forced. This gives at most ten images to inspect per starter. For each row separately, sort the entries of each image and discard duplicate images. Concatenate the resulting lists **without** discarding duplicates across rows.

The last column gives the counts. Removing 0 from the 49 resulting blocks leaves the 196 integers
$$7,\ldots,146,\qquad 154,\ldots,209$$
once each. Here is precise pseudocode for the finite calculation, with zero-based indices.

~~~text
partners = []
for B in starters:
    seen = empty set
    for x in B:
        u = inverse(R[x div 7])
        for a in [u, h*u]:
            row = []
            for y in B:
                p = a * R[y div 7]
                j = index of min(p,p*h) in R
                append 7*j + ((y-x) mod 7) to row
            insert sorted(row) into seen
    for row in seen:
        check row[0] == 0
        append row[1] through row[4] to partners
check sorted(partners) == [7..146] concatenated with [154..209]
~~~

These are exactly the points outside the group of 0. Translating any first point to 0 proves the assertion for every pair. Each block has five distinct points because the starters do and the action is by permutations. A repeated block would repeat a pair, so the eight orbits are disjoint. Every point occurs 49 times, giving $210\cdot49/5=2058$ blocks. The same incidence count within each orbit gives its middle column from the last column.

## File labels and checks

For each pair of coset indices in a group, take the smaller index. Rank these 15 smaller indices in increasing order starting at 0. Write $t$ for the rank of the group of $i$, and $e=0$ for the smaller index in the pair or $e=1$ for the larger. Replace internal number $7i+b$ by **file label** $t+15(b+7e)$. This is a bijection to 0 through 209 with groups the residue classes modulo 15. Sort numerically within blocks and then lexicographically by the five integers.

In Verify14.lean, representatives checks the coset table for distinct even permutations in canonical form and finds the mate of index 0. The theorem localCheck checks the calculation at 0 using a sum of powers of two. Each partner $y$ contributes $2^y$. The required sum has 196 set bits, so equality with a sum of 196 such terms forces all exponents to be distinct, since any carry would reduce their count. Both theorems are finite computations checked by the Lean 4.9.0 kernel without axioms. The transitivity argument above interprets them. Separately, allPairs checks the expanded schedule on file labels by compiled evaluation (Lean.ofReduceBool). The program compares bytes outside the kernel.

~~~sh
python -I build14.py
lean -j1 -s 65536 -M 1800 --run Verify14.lean blocks_14_15.txt
~~~

The block list uses one space between integers and a final LF on each line. It has 35,770 bytes and SHA-256 b1079cd272908001fc0cb8803abc02767eda52e800b79c1415cc9965b25bf09c.
