# A 5-GDD of type $22^{15}$

**Theorem.** There exists an index-one 5-GDD of type $22^{15}$ (330 points partitioned into 15 groups of size 22, and 5,082 blocks of size 5 covering every pair of points from distinct groups exactly once and no pair from the same group).

In Forbes (2023), *Group divisible designs with block size five*, Theorem 1.2 (`arXiv:2202.13911v2`), $g = 22$, $u = 15$ is listed among the possible exceptions for 5-GDDs of type $g^{15}$. This note records a self-contained construction using no external subdesign ingredients, together with direct finite verification of all $\binom{330}{2} = 54{,}285$ pairs.

## 1. Point set and group action

Define the nonabelian group of odd order $165$:
$$G_{165} = (\mathbb{Z}_{11} \rtimes C_5) \times \mathbb{Z}_3$$
where $C_5$ acts on $\mathbb{Z}_{11}$ by multiplication by $4 \bmod 11$ (multiplicative order $5$, with powers $4^c \bmod 11 = (1, 4, 5, 9, 3)$ for $c = 0,1,2,3,4$). Elements $(x, c, z) \in \mathbb{Z}_{11} \times \mathbb{Z}_5 \times \mathbb{Z}_3$ multiply by
$$(x_1, c_1, z_1) \cdot (x_2, c_2, z_2) = \bigl((x_1 + 4^{c_1} x_2) \bmod 11,\ (c_1 + c_2) \bmod 5,\ (z_1 + z_2) \bmod 3\bigr).$$
Encode $g = (x, c, z)$ as $\operatorname{id}(x, c, z) = 15x + 3c + z \in \{0,\dots,164\}$. Take two layers $l \in \{0, 1\}$ of $G_{165}$, giving $330$ points labelled
$$p(l, g) = 165 l + g \in \{0,\dots,329\}.$$
Because $165 = 11 \cdot 15$, the residue $p \bmod 15 = 3c + z \in \{0,\dots,14\}$ depends only on $(c, z)$ and partitions $\{0,\dots,329\}$ into $15$ groups of size $22$. Left multiplication $a \cdot p(l, g) = p(l, a \cdot g)$ preserves each layer and permutes the 15 groups.

Write $C=\{(0,c,0):c\in C_5\}$ and $a_u=(u,0,0)$. For the short orbits we use
$$S_u=C a_u=\{(4^c u\bmod 11,c,0):c\in C_5\}.$$

The starter $S_u$ is a right coset of $C$. Its left translates are exactly the left cosets of $H_u=a_u^{-1} C a_u$, since $S_u=a_u H_u$. Representatives with $c=0$ suffice because the projection of $H_u$ onto $C_5$ is bijective. Distinct parameters give subgroups intersecting only in the identity since each nontrivial power of the multiplier fixes only zero. In each such coset partition every possible first point occurs once and has the four outgoing differences in $H_u$ other than the identity. These can be read from the first entry of the starter to the other four.

For a full orbit each ordered pair of regular points in a starter gives one ordered pair at every possible first point of its layer, with unchanged difference and destination layer. This follows from the unique left multiplier carrying one given group element to another. Thus checking the difference list below proves exact coverage on the regular points. The finite certificates use the fact that $n$ powers of two summing to $2^n-1$ must have distinct exponents, since carrying would reduce the number of terms below the number of set bits.

## 2. The two block families

The orbit of an ordered cross-group pair $(a \cdot p, a \cdot q)$ is determined by the left-invariant triple $(l(p), l(q), g(p)^{-1} g(q))$ where $g(p)^{-1} g(q)$ has non-zero team ($154$ elements of $G_{165}$ per ordered layer pair, i.e. $4 \times 154 = 616$ directed differences, or $77 + 77 + 154 = 308$ unordered keys).

1. **Four short orbits, all in layer $l = 1$ ($4 \times 33 = 132$ blocks; $16$ directed differences).** For $u \in \{7, 8, 9, 6\}$, take the starter $\{165 + \operatorname{id}(4^c u \bmod 11, c, 0) : c \in \mathbb{Z}_5\}$ and develop under left multiplication by the 33 coset representatives $\operatorname{id}(x, 0, z)$ ($x \in \mathbb{Z}_{11}$, $z \in \mathbb{Z}_3$).

2. **Thirty full orbits ($30 \times 165 = 4{,}950$ blocks; $600$ directed differences).** Develop each starter below by left multiplication by all $165$ elements $a \in G_{165}$:
   - **23 blocks of layer-split $(2, 3)$** (covering all remaining $69$ layer-1 internal keys, $23$ layer-0 internal keys, and $138$ cross-layer keys):
     - `(165, 328, 287, 119, 39)`, `(165, 322, 269, 114, 4)`, `(165, 312, 275, 78, 41)`, `(165, 168, 227, 19, 58)`
     - `(165, 293, 249, 146, 149)`, `(165, 241, 329, 18, 159)`, `(165, 246, 308, 131, 133)`, `(165, 166, 290, 55, 81)`
     - `(165, 247, 245, 68, 9)`, `(165, 204, 203, 157, 1)`, `(165, 327, 284, 158, 115)`, `(165, 295, 306, 91, 42)`
     - `(165, 191, 219, 47, 126)`, `(165, 223, 258, 161, 139)`, `(165, 294, 256, 108, 35)`, `(165, 232, 226, 2, 44)`
     - `(165, 267, 302, 144, 121)`, `(165, 184, 236, 93, 87)`, `(165, 197, 297, 61, 69)`, `(165, 213, 221, 53, 70)`
     - `(165, 260, 190, 6, 17)`, `(165, 248, 310, 59, 28)`, `(165, 176, 319, 98, 97)`
   - **4 blocks of layer-split $(4, 1)$** (covering the remaining $16$ cross-layer keys and $24$ layer-0 internal keys):
     - `(165, 3, 122, 37, 72)`, `(165, 88, 25, 142, 84)`, `(165, 48, 101, 74, 16)`, `(165, 107, 129, 116, 65)`
   - **3 blocks of layer-split $(5, 0)$** (covering the final $30$ layer-0 internal keys):
     - `(0, 8, 39, 131, 162)`, `(0, 16, 36, 116, 127)`, `(0, 19, 68, 110, 153)`

The directed differences sum to $16 + 600 = 616$, covering all $616$ directed cross-group differences of $G_{165} \times \{0, 1\}$ bijectively. Total blocks: $132 + 4{,}950 = 5{,}082$.

## 3. Verification

- `build22.py` deterministically constructs `blocks_22_15.txt`.
- `test22.py` parses `blocks_22_15.txt` strictly, checks all $\binom{330}{2} = 54{,}285$ unordered pairs without symmetry assumptions ($50{,}820$ cross-group pairs once, $3{,}465$ same-group pairs absent, degree $77$ at all $330$ points), and passes adversarial corruption and relabelling self-tests.
- `Verify22.lean` (Lean 4.9.0, standard library only) checks the 616-difference bijection in the kernel (`g165KeysCheck`), all $330^2$ ordered pairs of the assembled design (`allPairs`), and exact row equality with `blocks_22_15.txt`.

## References

- A. D. Forbes, *Group divisible designs with block size five*, Australasian Journal of Combinatorics 87(1) (2023), 1–11 (`arXiv:2202.13911v2`).
