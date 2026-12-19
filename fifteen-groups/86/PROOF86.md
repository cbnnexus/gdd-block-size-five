# Fifteen groups of 86

An index-one 5-GDD of type $86^{15}$ exists. This is a possible exception in [Forbes (2023), Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3). We use the row and column construction of [Ling (1996), Chapter 3, Construction 6](https://uwspace.uwaterloo.ca/items/c843636e-142d-4ab8-b797-7996d832259d) and [Forbes, Lemma 2.2](https://arxiv.org/html/2202.13911v2) with a change. **Each cell contains two points.** This allows lines of size six in the design on the rows. We supply both required holey group divisible designs explicitly.

## The 43 rows

Use the field of order eight with polynomial basis $1,X,X^2$ modulo $X^3+X+1$. Encode the coefficients as bits starting with the constant term, so addition is XOR. Write $[z]$ for the integer encoding. Partition rows $0,\ldots,42$ into five consecutive parts of size eight and a last part of size three.

For each field pair $a,b$, take the five rows
$$
8i+[a+ib],\qquad 0\le i<5,
$$
where $i$ inside the brackets means the field element with encoding $i$. Append row $40+[b]$ if $[b]<3$. These 40 lines of size five and 24 lines of size six are a truncated transversal design. Two rows from different full parts specify two evaluations of a linear polynomial at distinct arguments, so determine $a,b$ uniquely. A row of the last part specifies $b$, and a row from a full part then determines $a$. Each line meets each part at most once.

Give row $p$ two points per column $c\in\mathbb Z_{15}$, with labels $30p+15e+c$ for bits $e=0,1$. Columns are the final groups. On a line we need all pairs in different rows and different columns. Within a part we need all pairs in different columns, including pairs in the same row.

## The two grids

Use local rows numbered in increasing order from zero. Encode the entry in a row as $x=15e+c$. Each line of the following tables gives the entries in successive rows of one long starter. A dash skips that row.

~~~text
five rows
 0  5  7 17 28
 0  7  2 24 25
 0 17 19 16 23
 0 24 13 25 29
 0 26 25  7 21

six rows
10  7 11 18  0  -
 3  1 12 21  -  0
 2 23 13  7  -  0
22 11 24  4  -  0
10 27 19  5  -  0
 6 29 16 17  -  0
25  9  8 26  -  0
20 28 18 14  -  0
~~~

For $k=5$ set $m=4$, and for $k=6$ set $m=1$. Develop each long starter by all 150 choices of

* a rotation by $r\in\mathbb Z_5$ of the first five rows, keeping row 5 fixed if present,
* the simultaneous map $(c,e)\mapsto(a+m^b c\bmod15,e+b\bmod2)$, for $a\in\mathbb Z_{15}$ and $b\in\{0,1\}$.

Also take short starters with entry $it\bmod15$ in each row $i=0,\ldots,4$ and no sixth entry. Use $t=6,9,12$ for five rows and $t=3,6$ for six rows. Apply only the 30 simultaneous maps to each short starter.

### Why the grids cover the right pairs

Orient a pair between the first five rows so the forward row difference modulo five is 1 or 2. Give it class 0 or 1 respectively. Orient a pair involving row 5 from that row to the other and give it class 2. For oriented entries $(c,e),(c',e')$ record the class and
$$
\big((e+e')\bmod 2,\ m^e(c'-c)\bmod 15\big).
$$
This is invariant since $m^2=1\bmod15$. In a class any two pairs with the same key are related by exactly one of the 150 maps. The ordinary row labels determine the rotation and the first entry determines $b,a$. The key then forces the second entry.

For the short starter of slope $t$, all five pairs in class $j=0,1$ have key $(j,0,(j+1)t\bmod15)$ since $5t=0\bmod15$. There is one such pair at each starting row. At each starting row the 30 maps cover its key exactly once for each possible first entry. Consequently each short starter supplies two whole keys.

The following finite check gives each key with nonzero last component once, 56 keys for five rows and 84 for six. It uses the tables above as stored in [build86.py](build86.py).

~~~python
from itertools import combinations, product
from build86 import LONG, SHORT

for k, m in [(5,4), (6,1)]:
    keys = [(j,0,(j+1)*t % 15) for t in SHORT[k] for j in range(2)]
    for row in LONG[k]:
        occupied = [i for i,x in enumerate(row) if x is not None]
        assert len(occupied) == 5
        for i,j in combinations(occupied,2):
            if j == 5 or j-i > 2:
                i,j = j,i
            h = 2 if i == 5 else (j-i)%5 - 1
            e,c = divmod(row[i],15)
            f,d = divmod(row[j],15)
            keys.append((h, e^f, m**e*(d-c)%15))
    assert sorted(keys) == list(product(range(k-3),range(2),range(1,15)))
~~~

This proves the two grids have precisely the required pair coverage. Their block counts are $5\cdot150+3\cdot30=840$ and $8\cdot150+2\cdot30=1260$.

## Filling the parts

Number the points of each part locally, starting at zero, in the same row, bit, column order. The three-row part needs a $6^{15}$ design. Use [Forbes, Theorem 2.1, p. 4](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=4). The eight full starters in the generator give every directed key $(x\bmod2,y-x\bmod90)$ with difference divisible by neither 15 nor 18 exactly once. Translating by all even residues gives every such pair once. Add the eighteen residue classes modulo 18 as blocks for the remaining pairs. There are 378 blocks.

For each eight-row part use a $16^{15}$ design obtained by inflating $4^{15}$ by four as in Forbes, Lemma 2.1.

1. Translate the three blocks below by all residues modulo 61.
   ~~~text
   0 1 15 43 50
   0 2 40 10 34
   0 3 16 25 20
   ~~~
   Their directed differences give each nonzero residue once. Delete point zero and the 15 blocks through it, using their remainders as columns of size four. Sort each remainder and order the columns lexicographically. Relabel the point at index $s$ in column $c$ as $15s+c$, counting from zero. The 168 surviving blocks cover precisely the cross-column pairs.
2. Keep the five positions of each surviving block in order of the original residues after translation and reduction modulo 61. For each $u,v$ in the field of order four with $X^2+X+1=0$, assign the five positions the copy indices
   $$
   (u,v,u+v,u+Xv,u+(X+1)v).
   $$
   Encode $0,1,X,X+1$ as $0,1,2,3$. Replace $15s+c$ with $15(4s+\text{copy index})+c$. Any two positions determine $u,v$ uniquely by linear independence. This gives all required pairs once in $168\cdot16=2688$ blocks.

## Assembly and checks

On a line or part with ordered rows $p_0,p_1,\ldots$, map local label $30i+x$ to $30p_i+x$ for $0\le x<30$. Two points in different columns whose rows are in different parts meet on exactly one line. If their rows are in the same part, they meet in that part's fill. Points in the same column never meet. Repetition of a block would repeat a pair. The resulting number of distinct blocks is
$$
40\cdot840+24\cdot1260+5\cdot2688+378=77{,}658.
$$
Each of the 1,290 points has $14\cdot86$ partners, so occurs 301 times.

Run in this folder with Python 3.10+ and Lean 4.9.0.

~~~sh
python -I build86.py
python -I test86.py
lean -j1 -s 65536 -M 1800 --run Verify86.lean blocks_86_15.txt
~~~

The generator checks every pair and writes the sorted list in ASCII with LF endings. Its 1,607,340 bytes have SHA-256 `67fae41d4eaf99af775c8c5964d8425c8f5d955f67e63f644d8e7bc7e553bfe2`. The second program checks the file and exercises rejection of damaged copies.

The Lean kernel verifies the two transversal design tests (using propositional extensionality), the two grid key tests and the two difference tests. Each completeness certificate sums $n$ powers of two with exponents below $n$ and obtains $2^n-1$. Any carry would reduce the number of set bits, so every exponent occurs once. The arguments above interpret the certificates. The separate full ordered-pair check uses compiled evaluation via Lean.ofReduceBool. The comparison with the multiset of lines on disk runs outside the kernel.

This is a finite existence proof. We make no claim of priority, resolvability or classification.
