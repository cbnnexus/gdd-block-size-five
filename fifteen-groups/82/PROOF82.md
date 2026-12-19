# A 5-GDD of type $82^{15}$

The schedule has 15 teams of 82 people (1,230 people total), 70,602 groups of five, and 287 groups per person. People are labelled $15p + j$, where $p \in \{0, \dots, 81\}$ is a master row and $j \in \{0, \dots, 14\}$ is a team. All constants and exact orderings are self-contained in [build82.py](build82.py).

Type $82^{15}$ is listed as a possible exception in Forbes (2023), [Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3) ([arXiv:2202.13911v2](https://arxiv.org/html/2202.13911v2)). We construct an explicit $\{5,7\}$-GDD of type $6^{11} 16^1$ on 82 points and apply Forbes's Lemma 2.2 with $w = 15$. All required fills ($6^{15}$ and $16^{15}$) and 15-column modified GDDs ($15^5$ and $15^7$) are self-contained and require no other open fifteen-group design. This is a single finite existence witness with no priority, classification, or resolvability claim.

## The 82-row master: a $\{5,7\}$-GDD of type $6^{11} 16^1$

Let the 82 master rows be partitioned into twelve groups:

- **66 ordinary points** $0, \dots, 65$, encoding $(x, l) \in \mathbb{Z}_{11} \times \{0, 1, 2, 3, 4, 5\}$ by $p = 11l + x$. For each $x \in \mathbb{Z}_{11}$, the six points $\{11l + x : 0 \le l \le 5\}$ form a group of size 6 (eleven groups of size 6).
- **16 special points** $66, \dots, 81$, forming one group of size 16, split into five fixed points $f_0, \dots, f_4$ (points $66, \dots, 70$) and eleven cycled points $c_0, \dots, c_{10}$ (points $71, \dots, 81$).

Define the shift $T_s(11l + x) = 11l + (x + s \bmod 11)$ on ordinary points ($s \in \mathbb{Z}_{11}$) and the order-five permutation of the ordinary points
$$
M(11l + x) = 11\,\rho(l) + (3x \bmod 11), \qquad \rho = (0)(1\,2\,3\,4\,5).
$$
Since $3^5 \equiv 1 \pmod{11}$, $M$ preserves the eleven groups of size 6 and partitions the 180 cross-group $\mathbb{Z}_{11}$-pair-orbits on $\{0,\dots,65\}$ into 36 orbits of length 5.

We use $M$ only to generate part of the master. Encode a directed pair up to shift by its two layers and its nonzero difference modulo 11. There are $6^2\cdot10=360$ keys, paired by reversal. No nonidentity power of $M$ fixes a key even up to reversal, since $3^i$ is neither $1$ nor $-1$ modulo 11 for $1\le i<5$.

Start from the nine seed blocks on $\{0, \dots, 65\}$:

- One $M$-invariant 6-block: $B_5 = \{0, 12, 25, 42, 49, 59\}$ (one point per layer, six distinct residues mod 11).
- Three 4-block seeds:
  $$A_0 = \{1, 7, 22, 31\},\quad A_1 = \{13, 23, 29, 20\},\quad A_2 = \{16, 41, 39, 21\}.$$
  Applying $M^0, M^1, M^2, M^3, M^4$ to $A_0, A_1, A_2$ produces 15 blocks of size 4. Together with $B_5$, these 16 blocks partition all 66 ordinary points $\{0,\dots,65\}$ (check the 66 entries for distinctness as in `master82`), and their 105 internal pairs cover 21 of the 36 $M$-orbits (105 of the 180 $\mathbb{Z}_{11}$-pair-orbits, including all 30 same-layer pair-orbits) once each.
- Five transversal 6-blocks (one point per layer, six distinct residues mod 11):
  $$
  \begin{aligned}
  B_0 &= \{0, 13, 28, 40, 54, 63\}, & B_1 &= \{0, 14, 31, 38, 48, 56\}, \\
  B_2 &= \{0, 15, 23, 36, 53, 60\}, & B_3 &= \{0, 17, 29, 43, 52, 57\}, \\
  B_4 &= \{0, 20, 27, 37, 45, 58\}.
  \end{aligned}
  $$
  Their $5 \times 15 = 75$ internal pairs cover the exact remaining 75 cross-layer $\mathbb{Z}_{11}$-pair-orbits once each.

Now form the master blocks:

1. For each $k \in \{0, \dots, 4\}$ and each $s \in \mathbb{Z}_{11}$, take $T_s(B_k) \cup \{66 + k\}$ (55 blocks of size 7). Because each $B_k$ has one point in every layer, every $f_k$ meets all 66 ordinary points once.
2. For each $s \in \mathbb{Z}_{11}$, take $T_s(B_5) \cup \{71 + s\}$ (11 blocks of size 7) and $T_s(A) \cup \{71 + s\}$ for each of the 15 blocks $A \in \{M^r(A_i)\}$ (165 blocks of size 5). Because $B_5$ and the 15 blocks $M^r(A_i)$ partition $\{0,\dots,65\}$, every $c_s$ meets all 66 ordinary points once.

Every cross-group pair among ordinary points occurs in exactly one block (since all 180 $\mathbb{Z}_{11}$-pair-orbits are covered once), every pair between an ordinary point and a special point occurs once, and no pair within any group occurs. In total there are 165 blocks of size 5 and 66 blocks of size 7.

## Local schedules (15 columns)

In each master line or group of size $k$, index its local rows $r \in \{0, \dots, k-1\}$ in increasing order of global row label, and encode local points by $15r + j$ ($0 \le j < 15$).

- **Five-row lines (5-MGDD of type $15^5$, 210 blocks).** From the 14 nonzero columns of the $5 \times 15$ difference matrix over $\mathbb{Z}_{15}$ developed by all 15 shifts modulo 15.
- **Seven-row lines (5-MGDD of type $15^7$, 441 blocks).** Seven starter blocks developed under the 63 maps $(r, 3a+b) \mapsto (2^i r + s \bmod 7,\ 3\rho_3^i(a) + (b+t \bmod 3))$ with $\rho_3 = (0\,1\,2)(3)(4)$, $s \in \mathbb{Z}_7$, $i, t \in \mathbb{Z}_3$. Their $7 \times 20 = 140$ directed starter pairs exhaust all 140 orbit keys once each.
- **Groups of six (5-GDD of type $6^{15}$, 378 blocks).** Forbes (2023), Theorem 2.1: eight full starters developed by all 45 even shifts modulo 90 plus the 18 residue classes modulo 18.
- **Group of sixteen (5-GDD of type $16^{15}$, 2,688 blocks).** Start with the $(61,5,1)$-BIBD generated over $\mathbb{Z}_{61}$ from $\{0,1,15,43,50\}$, $\{0,2,40,10,34\}$, $\{0,3,16,25,20\}$ (183 blocks). Deleting point 0 leaves 15 groups of size 4 and 168 blocks of size 5, a 5-GDD of type $4^{15}$. Inflate each point by 4 using $\mathrm{TD}(5,4)$ over $\mathrm{GF}(4) = \mathrm{GF}(2)[X]/(X^2+X+1)$ (blocks $(a, b, a+b, a+Xb, a+(X+1)b)$ for $a,b \in \mathrm{GF}(4)$, Forbes Lemma 2.1 with $h=4$) to obtain $168 \times 16 = 2{,}688$ blocks on 240 points.

## Checking the small certificates

For each test in [Verify82.lean](Verify82.lean), `complete` checks that $n$ keys in $[0,n)$ contribute powers of two summing to $2^n-1$. A repeated exponent would force a carry, leaving fewer than $n$ set bits. Thus every key appears once.

- For the master the 360 directed keys above certify ordinary pairs. The other tests check the partition for $c_0$ and the six layer indices of each six-point seed.
- For the matrix, each pair of rows gives all 15 differences. Removing the all-zero column leaves the nonzero differences, and translation gives each admissible pair once.
- For seven rows, normalize a directed pair by sending its first row to zero and its row difference to 1 or 3. Multiplication by 2 cycles the nonzero differences in two triples, so this determines $i,s$ uniquely. Choose $t$ so the first column is divisible by 3. The normalized pair has one of two differences, five first columns and fourteen possible second columns, hence 140 keys. Each comes from one starter pair.
- For six rows the residue classes modulo 18 cover exactly the pairs at nonzero differences divisible by 18. For every other allowed directed difference (excluding multiples of 15), the parity of the first point specifies an orbit under even shifts. Each of the $2\cdot80$ keys occurs once.
- For sixteen rows the three seeds modulo 61 give all 60 nonzero directed differences, so translation covers every pair once. The 15 blocks through zero, with zero removed, partition the other 60 points. Sort each block and then sort the groups lexicographically. A point at index $r$ in group $j$ becomes $15r+j$, using zero-based indices. Keep the original increasing order modulo 61 when applying the five coordinates of the transversal design. Every pair of coordinates gives all 16 ordered pairs of field elements, so replacing label $15r+j$ by $15(4r+c)+j$ with coordinate $c$ covers every required pair of copies once.

## Assembly and verification

Take any two people from different teams. If their rows belong to the same master group (including equal rows), only the fill of that group can cover them, and it does so once. Otherwise their rows lie together on exactly one master line, whose grid covers them once. A grid uses distinct rows and columns, and a fill uses distinct columns. This also excludes every teammate pair.

By Forbes (2023), Lemma 2.2 with $w = 15$, replacing each master line by its 5-MGDD and each master group by its 5-GDD yields a 5-GDD of type $82^{15}$ with
$$
11 \cdot 378 + 1 \cdot 2{,}688 + 165 \cdot 210 + 66 \cdot 441 = 4{,}158 + 2{,}688 + 34{,}650 + 29{,}106 = 70{,}602
$$
blocks on 1,230 points, degree 287 per point, all 706,020 cross-team pairs covered once, and all 49,815 teammate pairs absent.

Run from this folder with Python 3.10+ and Lean 4.9.0:

```sh
python -I build82.py
python -I test82.py
lean -s 65536 -M 2000 --run Verify82.lean blocks_82_15.txt
```

The sorted LF block list `blocks_82_15.txt` (1,446,480 bytes) has SHA-256 `0475f7714aa24e4c2ac7a1b50ecd5a4789748f175d9ff8962caf7c1545852090`. Lean verifies `master82`, `matrix`, `grid7Keys`, `fill6Keys`, and `fill4Keys` in the kernel without axioms, verifies `td54Check` in the kernel with `propext`, verifies all ordered pairs of the full 70,602-block schedule in `allPairs` via `native_decide` (`propext`, `Lean.ofReduceBool`), and compares the canonicalized rows against `blocks_82_15.txt` outside the kernel.
