# A 5-GDD of type $38^{15}$

**Theorem.** There exists an index-one 5-GDD of type $38^{15}$ (570 points partitioned into 15 groups of size 38, and 15,162 blocks of size 5 covering every pair of points from distinct groups exactly once and no pair from the same group).

In Forbes (2023), *Group divisible designs with block size five*, Theorem 1.2 (`arXiv:2202.13911v2`), $g = 38$, $u = 15$ is listed among the possible exceptions for 5-GDDs of type $g^{15}$. This note records a self-contained construction together with direct finite verification of all $\binom{570}{2} = 162{,}165$ pairs.

## 1. Point set and group action

Split each of the 15 groups of size 38 into **32 ordinary points** and **6 extra points** ($38 = 32 + 6$), giving $480$ ordinary points and $90$ extra points.

Let $\mathbb{F}_{16} = \mathbb{F}_2[X] / (X^4 + X + 1)$, with elements represented as integers $v \in \{0,\dots,15\}$ via binary polynomial coefficients and $\omega = X$ (integer $2$). The element $\omega^3 = X^3$ (integer $8$) has multiplicative order $5$, with powers:
$$(\omega^{3c})_{c=0}^4 = (1,\ 8,\ 12,\ 10,\ 15).$$

Define the nonabelian group of order $480$:
$$G_{480} = \mathbb{Z}_3 \times \mathbb{Z}_2 \times (\mathbb{F}_{16} \rtimes C_5)$$
with elements $(z, c, p, v) \in \mathbb{Z}_3 \times \mathbb{Z}_5 \times \mathbb{Z}_2 \times \mathbb{F}_{16}$ and multiplication
$$(z_1, c_1, p_1, v_1) \cdot (z_2, c_2, p_2, v_2) = \bigl((z_1 + z_2) \bmod 3,\ (c_1 + c_2) \bmod 5,\ p_1 \oplus p_2,\ v_1 \oplus \omega^{3 c_1} v_2\bigr).$$
Encode $g = (z, c, p, v)$ as the integer
$$\operatorname{enc}(z, c, p, v) = 32(5z + c) + 16p + v \in \{0,\dots,479\},$$
so the group index (team) is $t(g) = \lfloor g / 32 \rfloor = 5z + c \in \{0,\dots,14\}$, the parity bit is $p(g) = \lfloor g / 16 \rfloor \bmod 2$, and $v(g) = g \bmod 16$.

- **Ordinary points** are identified with $G_{480}$, labelled in $\{0,\dots,479\}$ by $\ell_{\text{ord}}(g) = 15 (g \bmod 32) + \lfloor g / 32 \rfloor$, so $\ell_{\text{ord}}(g) \equiv t(g) \pmod{15}$.
- **Extra points** are triples $(t, h, p) \in \{0,\dots,14\} \times \{0,1,2\} \times \{0,1\}$, labelled in $\{480,\dots,569\}$ by $\ell_{\text{ext}}(t, h, p) = 480 + 15(2h + p) + t$, so $\ell_{\text{ext}}(t, h, p) \equiv t \pmod{15}$.

The group $G_{480}$ acts on the ordinary points by left multiplication $a \cdot x$, and on the extra points via its quotient $G_{480} / \mathbb{F}_{16} \cong \mathbb{Z}_3 \times C_5 \times \mathbb{Z}_2$:
$$(z_a, c_a, p_a, v_a) \cdot (5z + c,\ h,\ p) = \bigl(5((z_a + z)\bmod 3) + ((c_a + c)\bmod 5),\ h,\ p_a \oplus p\bigr).$$
This action permutes the 15 groups $x \bmod 15$ and acts transitively on the $15 \times 2$ points of each extra orbit $h \in \{0, 1, 2\}$, with stabilizer $\mathbb{F}_{16}$ of order $16$.

Write $C=\{(0,c,0,0):c\in C_5\}$ and $a_u=(0,0,0,u)$. For the short orbits we use
$$S_u=C a_u=\{(0,c,0,\omega^{3c}u):c\in C_5\}.$$

The starter $S_u$ is a right coset of $C$. Its left translates are exactly the left cosets of $H_u=a_u^{-1} C a_u$, since $S_u=a_u H_u$. Representatives with $c=0$ suffice because the projection of $H_u$ onto $C_5$ is bijective. Distinct parameters give subgroups intersecting only in the identity since each nontrivial power of the multiplier fixes only zero. In each such coset partition every possible first point occurs once and has the four outgoing differences in $H_u$ other than the identity. These can be read from the first entry of the starter to the other four.

For a full orbit each ordered pair of regular points in a starter gives one ordered pair at every possible first point of its layer, with unchanged difference and destination layer. This follows from the unique left multiplier carrying one given group element to another. Thus checking the difference list below proves exact coverage on the regular points. The finite certificates use the fact that $n$ powers of two summing to $2^n-1$ must have distinct exponents, since carrying would reduce the number of terms below the number of set bits.

## 2. The four block families

The orbit of an ordered ordinary pair $(a\cdot x, a\cdot y)$ in distinct groups is determined by its left-invariant directed difference $x^{-1} y \in G_{480} \setminus \{t = 0\}$ ($448$ directed elements, or $224$ unordered inverse pairs). Every extra-ordinary cross-group pair is covered once iff for each $h \in \{0,1,2\}$, the 7 mixed starters containing extra point $(t=0, h, p=0)$ contain 28 ordinary points whose pairs $(t(x), p(x))$ cover all $14 \times 2 = 28$ slots with $t \in \{1,\dots,14\}$ and $p \in \{0,1\}$ exactly once (since each extra point has stabilizer $\mathbb{F}_{16}$ of size 16, each slot's orbit covers all 16 ordinary points of that $(t, p)$ class).

1. **Four short ordinary orbits ($4 \times 96 = 384$ blocks; $16$ directed differences).** Take $S_u$ for $u \in \{13, 4, 9, 10\}$ and develop each by left multiplication (equivalently, left multiplication by all $a \in G_{480}$ deduplicated, or by the 96 elements with $c(a) = 0$).

2. **Nine full ordinary orbits ($9 \times 480 = 4{,}320$ blocks; $180$ directed differences).** Left-multiply each starter below by all $a \in G_{480}$:
   - `(0, 38, 85, 292, 449)`
   - `(0, 32, 76, 213, 432)`
   - `(0, 33, 70, 103, 349)`
   - `(0, 36, 111, 238, 477)`
   - `(0, 41, 308, 372, 436)`
   - `(0, 73, 178, 271, 367)`
   - `(0, 35, 198, 357, 450)`
   - `(0, 39, 327, 363, 420)`
   - `(0, 46, 262, 388, 461)`

3. **Twenty-one mixed orbits ($21 \times 480 = 10{,}080$ blocks; $252$ directed ordinary differences and all $90 \times 448$ extra-ordinary cross-group pairs).** For each $(h; x_0, x_1, x_2, x_3)$ below, form the starter $\{\ell_{\text{ext}}(0, h, 0), \ell_{\text{ord}}(x_0), \ell_{\text{ord}}(x_1), \ell_{\text{ord}}(x_2), \ell_{\text{ord}}(x_3)\}$ and act by all $a \in G_{480}$:
   - $h = 0$: `(99, 293, 186, 346)`, `(174, 331, 84, 284)`, `(78, 352, 120, 471)`, `(47, 421, 240, 377)`, `(202, 391, 308, 446)`, `(129, 236, 49, 218)`, `(261, 455, 152, 403)`
   - $h = 1$: `(77, 300, 61, 215)`, `(224, 321, 186, 438)`, `(111, 429, 310, 476)`, `(270, 353, 120, 404)`, `(134, 384, 273, 348)`, `(34, 205, 83, 380)`, `(167, 457, 149, 246)`
   - $h = 2$: `(132, 326, 61, 310)`, `(40, 448, 87, 434)`, `(229, 359, 273, 410)`, `(171, 399, 214, 372)`, `(260, 417, 113, 189)`, `(64, 290, 250, 339)`, `(97, 207, 158, 465)`

   Each block has four distinct non-zero teams; for each $h$, the 28 ordinary points partition $\{1,\dots,14\} \times \{0,1\}$ once each, and the total ordinary differences covered are $16 + 180 + 252 = 448$, covering $G_{480} \setminus \{t = 0\}$ bijectively.

4. **Extra-point fill ($378$ blocks; all $90 \times 84 / 2 = 3{,}780$ extra-extra cross-group pairs).** Place Forbes's 5-GDD of type $6^{15}$ (Forbes 2023, Theorem 2.1, `arXiv:2202.13911v2`) on the 90 extra points $480 + x$ ($x \in \{0,\dots,89\}$):
   - 8 base blocks `(80, 41, 45, 18, 25)`, `(0, 1, 41, 67, 88)`, `(0, 21, 29, 63, 73)`, `(0, 14, 39, 40, 71)`, `(0, 5, 34, 81, 83)`, `(0, 4, 13, 16, 84)`, `(0, 8, 32, 52, 85)`, `(0, 11, 17, 42, 79)` developed by $+2 \bmod 90$ ($360$ blocks), and
   - 18 short blocks $\{18i + j : 0 \le i < 5\}$ for $0 \le j < 18$.

For the fill, an ordered pair on the 90 points is classified under translation by two by the parity of its first point and its difference modulo 90. The short blocks cover the four nonzero multiples of 18 for each parity. Removing these and the multiples of 15 leaves 80 differences per parity. The eight base blocks give each of the resulting 160 keys once, as checked by fill6Keys.

Total blocks: $384 + 4{,}320 + 10{,}080 + 378 = 15{,}162$.

## 3. Verification

- `build38.py` deterministically constructs `blocks_38_15.txt`.
- `test38.py` parses `blocks_38_15.txt` strictly, checks all $\binom{570}{2} = 162{,}165$ unordered pairs without symmetry assumptions ($151{,}620$ cross-group pairs once, $10{,}545$ same-group pairs absent, degree $133$ at all $570$ points), and passes adversarial corruption and relabelling self-tests.
- `Verify38.lean` (Lean 4.9.0, standard library only) checks multiplication closure, commutativity, associativity, distributivity and the indicated powers in GF(16) (`gf16Check`), mixed-slot partition (`mixedSlotsCheck`), exact 448-difference bijection (`g480KeysCheck`), Forbes's $6^{15}$ difference bijection (`fill6Keys`), all $570^2$ ordered pairs of the assembled design (`allPairs`), and exact row equality with `blocks_38_15.txt`.

## References

- A. D. Forbes, *Group divisible designs with block size five*, Australasian Journal of Combinatorics 87(1) (2023), 1–11 (`arXiv:2202.13911v2`).
