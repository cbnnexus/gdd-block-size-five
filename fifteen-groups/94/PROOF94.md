# A 5-GDD of type $94^{15}$

A. D. Forbes lists this type as a possible exception in [Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3), *Australasian Journal of Combinatorics* 87 (2023). We apply [Lemma 2.2](https://arxiv.org/html/2202.13911v2) with $w=15$. The argument below gives the whole construction.

## A partition of the row pairs

Start with $(i,v)$ for $0\le i<5$ and $v\in\mathbb F_{19}$. Take the five verticals of constant $i$ and all graphs $v=ai+b$. Every pair belongs to exactly one of these sets by interpolation or equality of first coordinates.

Delete $(0,0)$. Call the remaining parts of sets through that point **groups**. These are one group of 18 on the first vertical and 19 groups of four, one for each slope. They partition the 94 remaining points, which we call rows. The other sets are **lines**, comprising four verticals of length 19 and 342 graphs of length five. Two different rows belong either to one group or to one line, exclusively.

Number rows by $p=19i+v-1$, taking residues from 0 to 18. In each set take rows in increasing order. Each row gets 15 people $15p+j$, with team $j$ from 0 to 14. A local label $15r+j$ refers to row number $r$ within the set, starting at zero.

## Cover pairs on a line

A grid on a line must cover exactly once the pairs differing in both row and team, and no others. All small arrays below are in [ingredients.json](ingredients.json).

**Five rows.** For each noninitial column of the matrix dm15, put its five entries on rows 0 through 4 as team numbers. Add a common shift modulo 15 in all 15 ways. For any two matrix rows the 15 differences are a permutation of the residues, with zero in the omitted column. Thus every required pair occurs exactly once in the 210 blocks.

**Nineteen rows.** Decode the nine rows of mgdd19 into local pairs $(r,j)$. Apply all 399 maps
$$
(r,j)\longmapsto (ar+b\bmod 19,T_t(j)),
\qquad a\in\{1,7,11\},\quad b\in\mathbb F_{19},\quad t\in\mathbb Z_7 .
$$
Here $T_t$ adds $t$ cyclically on each of 0–6 and 7–13, fixing 14.

For a directed pair record the coset of its nonzero row difference modulo multiplication by $\{1,7,11\}$, and the team pair up to common shift. The six cosets have representatives $1,2,4,8,5,10$. The 30 team classes consist of 12 within a copy (two choices of copy and six nonzero differences), 14 across copies (two directions and seven differences) and four using 14. These data determine the orbit. Between any two directed pairs with the same data the multiplier is unique, then the translation is unique, and a team other than 14 determines the shift.

The nine starters give the $6\cdot30=180$ distinct keys once each. This small finite check can be reproduced by taking all 20 ordered pairs per starter, removing their keys from the full set and rejecting a missing key. In [Verify94.lean](Verify94.lean), gridKeys checks the equivalent bit sum. For $n$ keys in $[0,n)$, the sum of their powers of two equals $2^n-1$ precisely when they occur once each. Any carry would leave fewer than $n$ one-bits. This proves the grid property for the $9\cdot399=3591$ blocks.

## Cover pairs inside a group

**Four rows.** Translate the three sets bibd61 modulo 61. Their 60 directed nonzero differences occur once each (diff61), so the translates cover every pair once. Remove 0. The 15 sets through 0 give 15 teams of four after deletion. Number them in starter order, then in order of shift from 0 to 60, with the four remaining elements sorted to assign local rows. The 168 sets avoiding 0 cover precisely the cross-team pairs.

**Eighteen rows.** Use the [size-18 recipe](gdd_18_15.json) unchanged. Translate the 25 full starters modulo 270 by $2t$ for $0\le t<135$, and take the 27 sets of points congruent to $2t$ modulo 54 for $0\le t<27$. The [difference proof](../18/PROOF18.md) verifies this ingredient. Alternatively check all pairs of its 270 points directly, as in [rebuild94.py](rebuild94.py).

## Assembly

Take all four kinds of blocks just described. Any pair on different teams in the same row or in two rows of one group occurs once in its group construction. In every other case a pair on different teams occurs once on the unique line joining the rows. The two rules are disjoint and both exclude teammates. The block count is
$$
342\cdot210+4\cdot3591+19\cdot168+3402=92778.
$$
Each person meets $14\cdot94$ others, four per block, hence occurs 329 times.
