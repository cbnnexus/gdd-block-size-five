# Fifteen groups of 74

An index-one 5-GDD of type $74^{15}$ exists. This is one of the possible exceptions in [Forbes (2023), Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3). We give a finite construction using [Lemma 2.2 of that paper](https://arxiv.org/html/2202.13911v2). The key ingredient is a pairwise balanced design of order 75 with block sizes 5 and 7.

## Ten starters on 75 points

Encode point $(i,x)$ as $25i+x$, with $0\le i<3$ and $x\in\mathbb Z_{25}$. Take each of these ten rows and add the same $s\in\mathbb Z_{25}$ to all second coordinates, leaving layer $i$ unchanged. Use all 25 values of $s$.

~~~text
 0 25 50 51 53 57 67
 7 20 26 50 55
17 27 32 50 62
 1 21 30 42 50
 6  9 13 23 50
 4 10 36 37 50
 3 19 39 41 50
31 34 38 48 50
11 12 29 35 50
14 16 28 44 50
~~~

For each ordered pair $((i,x),(j,y))$ in a starter, record $(i,j,y-x\bmod 25)$. Within one layer the difference must be nonzero. A direct check gives every allowed key once. One can verify this by recording the unsigned differences 1 to 12 for each single layer, then the directed differences 0 to 24 from each lower layer to each higher layer. The following equivalent check uses both orientations.

~~~python
from collections import Counter
from itertools import permutations
from build74 import SEEDS

got = Counter((a//25, b//25, (b-a)%25)
              for row in SEEDS for a, b in permutations(row, 2))
assert got == {(i,j,d): 1 for i in range(3) for j in range(3)
               for d in range(25) if i != j or d != 0}
~~~

There are $3\cdot24+6\cdot25=222$ keys, matching $7\cdot6+9\cdot5\cdot4$. Given any ordered pair of distinct points, its key chooses a unique starter pair. Exactly one translation takes the first point to its target, and equality of differences takes the second point to its target too. Thus the 25 sevens and 225 fives cover every unordered pair exactly once.

The last three starters are obtained by exchanging the first two layers of the preceding three. This reduces the search, but the proof checks all ten rows directly.

## From 75 points to 74 rows

Delete point 74. Each occurrence of layer 2 in a starter gives exactly one translate through 74. Thus five sevens and eleven fives contain it. Remove these blocks and use their remainders as **groups** of sizes six and four. They partition the remaining points by uniqueness of the pair containing 74 and any given other point. The **lines** left over are 20 sevens and 214 fives. They contain exactly once every pair from different groups and never contain two points of one group. This is a $\{5,7\}$-GDD of type $4^{11}6^5$.

## Four local schedules

Replace row $p$ by the 15 points $15p+j$ for $0\le j<15$. The final groups (teams) are the columns $j$. On each line or group above, number its rows in increasing order starting at zero. Local label $15r+j$ maps to $15p+j$ where $p$ is the row of local index $r$.

The [generator](build74.py) and [Lean check](Verify74.lean) include all constants. On a line we need to cover every pair that differs in both row and column. On a group we need to cover every pair in different columns, including those sharing a row.

- **Five-row line.** The five rows of the difference matrix in the Lean file have pairwise differences running through all residues modulo 15 exactly once. Omit the all-zero first column. For each remaining column $c$, use the five points $(r,c_r+t\bmod 15)$ for every $t\in\mathbb Z_{15}$. The difference determines $c$ and the first column label determines $t$. This gives 210 blocks.
- **Seven-row line.** Take the seven starters in the generator. Write the column as $3a+b$ with $0\le a<5$ and $0\le b<3$. Apply all 63 maps taking $(r,3a+b)$ to
  $$
  (2^i r+s\bmod 7,\;3\rho^i(a)+(b+t\bmod3)),
  $$
  with $\rho=(0\,1\,2)(3)(4)$, $0\le i,t<3$, $0\le s<7$. These maps form a group. For any directed pair in different rows and columns, exactly one map makes the first row zero, the row difference 1 or 3, and the first column divisible by 3. Indeed doubling cycles the nonzero differences in two triples. This gives $2\cdot5\cdot14=140$ normalized keys. The seven starters give all 140 once, so their images cover the required pairs once in 441 blocks.
- **Group of four rows.** Develop $\{0,1,15,43,50\}$, $\{0,2,40,10,34\}$ and $\{0,3,16,25,20\}$ by all translations modulo 61. The 60 directed differences are exactly 1 through 60, so every pair occurs once. Delete zero and the 15 blocks through it, using the remainders as columns. Sort each remainder, then sort the columns lexicographically. A point at index $r$ in column $j$ gets local label $15r+j$. The 168 surviving blocks cover precisely the required pairs.
- **Group of six rows.** Use the size-six design of [Forbes, Theorem 2.1, p. 4](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=4). The 18 residue classes modulo 18 cover the nonzero differences divisible by 18 on $\mathbb Z_{90}$. The eight full starters have all 160 directed keys once, where a key is the parity of the first point and a difference divisible by neither 15 nor 18. Developing by even shifts thus completes every cross-column pair exactly once. There are $18+8\cdot45=378$ blocks.

## Assembly

Take a pair from different teams. If its rows are in the same group, including the case of a single row, it occurs exactly once in that group's schedule and nowhere else. Otherwise its rows determine one line, whose schedule contains it exactly once. Every local schedule excludes pairs from one team. This proves the claim. A repeated block would repeat a pair, so the blocks are distinct. The count is

$$
214\cdot210 + 20\cdot441 + 11\cdot168 + 5\cdot378 = 57{,}498.
$$

Each of the 1,110 points has $14\cdot74$ partners and hence lies in 259 blocks. There are 574,980 cross-team pairs and 40,515 teammate pairs.

## Checks and scope

From this folder, with Python 3.10+ and Lean 4.9.0, run

~~~sh
python -I build74.py
lean -j1 -s 65536 -M 1800 --run Verify74.lean blocks_74_15.txt
~~~

The first command regenerates the numerically sorted list (ASCII, LF, 1,149,960 bytes, SHA-256 `2cfec0c73437de6201997529faf6e7e4c37504414ff734a3aa9a0915c3bb4023`) and checks every pair. The Lean kernel checks the five arithmetic certificates for the starters and local ingredients without axioms. Each completeness check uses $n$ powers of two with exponents below $n$. If the sum is $2^n-1$, no carry occurred since any carry reduces the number of set bits. Hence every exponent occurs once. The arguments above interpret these checks. The separate full test of ordered pairs relies on compiled evaluation ($\mathrm{Lean.ofReduceBool}$). The file comparison checks the multiset of block lines outside the kernel.

This example makes no claim about priority, classification, resolvability or other team sizes.
