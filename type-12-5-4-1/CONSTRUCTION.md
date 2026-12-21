# A 5-GDD of type $12^5 4^1$

Five teams of twelve people and one team of four can meet in 168 groups of five. Each pair from different teams meets exactly once. Teammates never meet.

For a small certificate, start with nine rows of length five and five rows of length four. Translate them modulo 12. The key step is to split the 60 resulting fours into four collections, each covering all 60 people on the large teams. Each person on the small team then joins one collection.

## Construction

Label the large teams $G_i=\{12i+x:0\le x<12\}$ for $0\le i<5$ and the small team $S=\{60,61,62,63\}$. A row with shift $g$ takes person $12i+((x_i+g)\bmod 12)$ from column $i$. A dash skips the team.

~~~text
 x0 x1 x2 x3 x4       shifts
  0 10  1  8  3       all
  0  1  5  9 11       all
  0  4  2 11  5       all
  0  5 10  6  7       all
  0  0  9  3  8       all
  0  2  8  7  6       all
  0  3  4  2  0       all
  0  8  7 10  2       all
  0  9 11  1  4       all

  -  0  0  0  0       9  4  2
  0  -  0  5  1       0 10  5
  0  6  -  0  9       6  1 11
  0 11  6  - 10       9  7  2
  0  7  3  4  -       3  4  8
~~~

* Use each of the first nine rows with all twelve shifts. This gives 108 meetings.
* For each of the last five rows, take each listed shift $h$ and each $t=0,1,2,3$. Use shift $h+3t$ and add person $s_t$, where $(s_0,s_1,s_2,s_3)=(60,62,61,63)$. This gives 60 more meetings.

For example, the last row at $h=3$ and $t=0$ gives $\{3,22,30,43,60\}$. At $t=1$ it gives $\{6,13,33,46,62\}$.

## Proof

In every short row, the three shifts listed are congruent to $0,1,2$ respectively modulo 3. Adding $0,3,6,9$ to each gives every shift modulo 12 once. Thus all fourteen rows use every shift once.

For $i<j$, read $x_j-x_i$ modulo 12 down the rows containing both columns. Here are all ten checks, with A and B representing 10 and 11. Each line contains every residue exactly once.

~~~text
 ij   long rows   short rows
 01   A14502389      6B7
 02   152A9847B      063
 03   89B6372A1      504
 04   3B5786024      19A
 12   34A5961B2      078
 13   A87135B24      069
 14   5A1284967      03B
 23   74986BA32      051
 24   2639BA875      014
 34   72615BA43      089
~~~

Two people $12i+a$ and $12j+b$ therefore determine one row by their difference $b-a$ and one shift $a-x_i$, both taken modulo 12. This proves exact coverage between large teams.

For person 60, the residues used in each column of the five short rows at the listed shifts are as follows. Each triple is in shift order.

~~~text
 team    row omitting team
         0    1    2    3    4
 G0     ---  0A5  61B  972  348
 G1     942  ---  075  861  AB3
 G2     942  0A5  ---  318  67B
 G3     942  53A  61B  ---  780
 G4     942  1B6  3A8  750  ---
~~~

Each line again contains every residue once. For person $s_t$, add $3t$ to the entire table modulo 12. This permutes the residues, so every member of $S$ meets all 60 others outside $S$ exactly once.

Each meeting uses five different teams. Repeating a meeting would repeat a pair. This proves that the 168 distinct meetings form an index-one 5-GDD of the stated type.

## Context and scope

[Abel, Ge, Greig and Ling, Theorem 6 (2009)](https://doi.org/10.1016/j.disc.2008.05.008) gave a sufficient condition for type $g^5m^1$ with two possible exceptions. [Forbes, Theorems 3.1 and 3.2 (2023), pp. 7–9](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=9) constructed $12^5 8^1$ and listed $(12,4)$ as the only possible exception under $g\equiv m\equiv 0\pmod 4$ and $m\le 4g/3$. The construction above supplies that case. The proof here concerns only $12^5 4^1$ and makes no priority claim.

## Verification

[All 168 meetings](blocks_12_5_4_1.txt) use the labels above. Run `python replay.py` with Python 3.10 or newer to regenerate the meetings from this page, check both tables and compare every pair against the definition. Add `--emit` to print the sorted blocks.

[Design12_5_4_1.lean](Design12_5_4_1.lean) proves existence directly from the explicit blocks in Lean 4.9.0. Run `lean Design12_5_4_1.lean` with that version. The formal proof checks group sizes, block structure and pair multiplicities. The translation recipe, historical context and literature review are outside the formal proof.
