# A 5-GDD of type $58^{15}$

The schedule has 15 teams of 58 people, 35,322 meetings of five, and 203 meetings per person. People are labelled $15p+j$, where $p$ is a row from 0 to 57 and $j$ is a team from 0 to 14. All arrays and exact orders are in [build58.py](build58.py).

This type is a possible exception in Forbes (2023), [Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3). We use [Lemma 2.2](https://arxiv.org/html/2202.13911v2) with 15 columns. The same paper cites Abel and Assaf for the required modified designs. We supply explicit grids here. This is a finite consequence of the construction and ingredients, with no priority or classification claim.

## The 58 rows

Use the [58-row construction](https://github.com/cbnnexus/gdd-block-size-five/blob/bf0e415268da9adf8927f912f275b7fa272a322e/eleven-groups/PLANE.md) over the field of eight elements, with arithmetic modulo $X^3+X+1$ and elements numbered by their binary coefficients, so $X=2$. Start with all $(x,y)$, omitting $y=x^2$ and $y=Xx^2$ for nonzero $x$. Append eight slope rows $(8,m)$. Number the retained rows in lexicographic order.

Rows with the same first coordinate form a group. There are seven groups of six and two of eight. For each $m,t$ take all retained points satisfying $y=mx+t$ together with the slope row $(8,m)$. Two rows in different groups lie together on exactly one of these lines by interpolation, including the case of a specified slope and one finite point.

For $m,t$ both nonzero each equation $ax^2+mx+t=0$ with $a=1,X$ has zero or two roots, since a root and its translate by $m/a$ are distinct roots. Both are nonzero and the two equations have disjoint root sets. When exactly one of $m,t$ is zero each equation has one nonzero root, by bijectivity of squaring or by division by $x$. Neither equation has a nonzero root when both vanish. Line sizes are therefore 5, 7 or 9, respectively occurring 7, 42 and 15 times by enumeration.

## Local schedules

In each line or group, let $r$ be the local row number in increasing order from zero. Encode a local point by $15r+j$. On lines we cover precisely the pairs differing in both row and team. On groups we cover precisely the pairs differing in team, including pairs on the same row.

- **Five-row lines.** The five matrix rows in grid5 have 14 entries each. For each two rows their columnwise differences modulo 15 are the 14 nonzero residues once each. Take one column for the five team numbers and add a common shift in all 15 ways. The difference fixes the column and one team fixes the shift.
- **Seven-row lines.** Write $j=3a+b$. Use the seven starters in grid7 with all 63 maps
$$
(r,a,b)\longmapsto (2^i r+s\bmod 7,\ \rho^i(a),\ b+t\bmod 3),
$$
where $\rho=(0\,1\,2)$ fixes 3 and 4, and $i,t$ range from 0 to 2 while $s$ ranges from 0 to 6. Every directed pair differing in both coordinates has a unique normalization. Choose $i$ to put the row difference in $\{1,3\}$, then set the first row and first $b$ to zero by translation. The remaining choices are two differences, five first teams and fourteen second teams. The $7\cdot20$ directed pairs from the starters have all 140 keys exactly once.
- **Nine-row lines.** Use the six starters in grid9 with all 126 maps $(r,j)\mapsto(\pm r+s\bmod9,T_t(j))$. Shift the two team sets 0–6 and 7–13 cyclically by the same $t$ modulo 7, fixing 14. Take all nine $s$ and seven $t$. Normalize the first row to zero and the row difference to 1–4, and shift the first nonfixed team in the pair to the start of its set. There are $15\cdot14/7=30$ ordered team classes since at least one team moves. The $6\cdot20$ directed starter pairs have all 120 keys exactly once.
- **Groups of six.** Use Forbes's Theorem 2.1 for $6^{15}$. The eight full starters translate by all even shifts modulo 90. Their 160 directed pairs give every combination of starting parity and difference not divisible by 15 or 18 exactly once. Add the 18 residue classes modulo 18 to cover the remaining cross-team pairs.
- **Groups of eight.** Use Ling (1996), [Chapter 3, Lemma 5, p. 63](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download#page=77). On residues modulo 112 the team is the residue modulo 14 and the row is the quotient on division by 14. Translate the four fives and two fours in fill8 by all 112 shifts. Their directed differences cover each residue not divisible by 14 exactly once. Append to each translated four the point of team 14 on row $4i+(t\bmod4)$, where $i=0,1$ indexes the four and $t$ is the shift. Each four represents all residues modulo four, so each added point meets each ordinary point once.

The maps for each grid form a group. The unique normalizations give a unique map from a starter pair to any pair with the same key. All finite key and difference assertions can be checked by crossing off the keys in order, or by the bit sums in [Verify58.lean](Verify58.lean). For $n$ keys in $[0,n)$, adding their powers of two gives $2^n-1$ precisely when each occurs once, since any carry reduces the number of one-bits.

## Assembly and verification

Take the union of all local schedules, replacing local rows by their global numbers. Each cross-team pair belongs either to one group or to one line joining rows in different groups. Exactly one corresponding local block covers it. No block contains teammates. The count is
$$
7\cdot210+42\cdot441+15\cdot756+7\cdot378+2\cdot672=35322.
$$

Run from this folder with Python 3.10 or later and Lean 4.9.0.

```sh
python -I build58.py
python -I test58.py
lean -s 65536 -M 1600 --run Verify58.lean blocks_58_15.txt
```

Python checks the components, writes the full list in numeric lexicographic order with LF endings, tests all 378,015 pairs and runs corruption tests. The list has SHA-256 `34dfeba7fd6ecc1718f7bfdd22f699882129974d1015f5fe9e7ca6c7c1c8360a`. Lean checks the master and local keys in the kernel (only propext for the master). The full ordered pair check trusts compiled evaluation via `native_decide`. The comparison with the text file runs outside the kernel.
