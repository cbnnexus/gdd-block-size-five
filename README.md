# Group divisible designs with block size five

This repository holds group divisible designs with block size 5 and index 1 (5-GDDs), each with its recipe, all of its blocks, a proof and the programs that check them. The designs below address possible exceptions in Theorems 1.2 and 3.2 of A. D. Forbes, [Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf), *Australasian Journal of Combinatorics* 87(1) (2023), 1–11 ([arXiv:2202.13911](https://arxiv.org/abs/2202.13911)).

## Mixed group sizes (Forbes, Theorem 3.2)

[Five teams of twelve and one of four](type-12-5-4-1/) can meet in 168 groups of five. Every pair of people from different teams meets exactly once, and teammates never meet. This design of type $12^5 4^1$ supplies the case $(g,m)=(12,4)$ left open in [Theorem 3.2, p. 9](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=9).

The [construction](type-12-5-4-1/CONSTRUCTION.md) generates [all 168 meetings](type-12-5-4-1/blocks_12_5_4_1.txt) from fourteen rows. The folder includes two Python checks and a Lean 4.9.0 proof.

## Equal group sizes (Forbes, Theorem 1.2)

| Type | Points | Groups | Blocks | Folder |
|---|---|---|---|---|
| $3^{65}$ | 195 | 65 of size 3 | 1,872 | [type-3-65/](type-3-65/) |
| $2^{95}$ | 190 | 95 of size 2 | 1,786 | [type-2-95/](type-2-95/) |
| $2^{115}$ | 230 | 115 of size 2 | 2,622 | [type-2-115/](type-2-115/) |
| $14^{11}, 18^{11}, 22^{11}, 26^{11}, 38^{11}, 58^{11}$ ($22^{11}$ known from Ling 1996) | 154–638 | 11 of size $g$ | 35,684 total | [eleven-groups/](eleven-groups/) |
| $10^{7}, 10^{27}, 10^{39}, 10^{47}$ and $50^{27}$ | 70–1,350 | 7, 27, 39 or 47 of size 10; 27 of size 50 | 109,690 total | [groups-of-ten/](groups-of-ten/) |
| $14^{15}$ | 210 | 15 of size 14 | 2,058 | [fifteen-groups/14/](fifteen-groups/14/) |
| $18^{15}$ | 270 | 15 of size 18 | 3,402 | [fifteen-groups/18/](fifteen-groups/18/) |
| $22^{15}$ | 330 | 15 of size 22 | 5,082 | [fifteen-groups/22/](fifteen-groups/22/) |
| $26^{15}$ | 390 | 15 of size 26 | 7,098 | [fifteen-groups/26/](fifteen-groups/26/) |
| $38^{15}$ | 570 | 15 of size 38 | 15,162 | [fifteen-groups/38/](fifteen-groups/38/) |
| $58^{15}$ | 870 | 15 of size 58 | 35,322 | [fifteen-groups/58/](fifteen-groups/58/) |
| $74^{15}$ | 1,110 | 15 of size 74 | 57,498 | [fifteen-groups/74/](fifteen-groups/74/) |
| $82^{15}$ | 1,230 | 15 of size 82 | 70,602 | [fifteen-groups/82/](fifteen-groups/82/) |
| $86^{15}$ | 1,290 | 15 of size 86 | 77,658 | [fifteen-groups/86/](fifteen-groups/86/) |
| $94^{15}$ | 1,410 | 15 of size 94 | 92,778 | [fifteen-groups/94/](fifteen-groups/94/) |

## Spectrum for six or more groups

Combining Forbes (2023), Theorem 1.2, the 24 positive designs in the table above, the three Zenodo designs ($2^{75}$, $6^{35}$, $6^{95}$), the classical $2^{11}$ determinant obstruction, and the computer-assisted $2^{15}$ exclusion in [type-2-15/](type-2-15/) gives a single computer-assisted classification for every $u \ge 6$:

> For all integers $g \ge 1$ and $u \ge 6$, an index-one 5-GDD of type $g^u$ exists if and only if $4 \mid g(u-1)$, $20 \mid g^2 u(u-1)$, and $(g, u) \notin \{(2, 11), (2, 15)\}$.

The folder [spectrum/](spectrum/) holds the [combined proof](spectrum/README.md), [reproduction guide](spectrum/VERIFY.md), SHA-256 [manifest](spectrum/manifest.tsv) linking all 27 positive witnesses, Python verifiers (`verify.py`, `sources.py`, `audit.py`, and independent `check_independent.py`), and Lean 4.9.0 files (`Spectrum.lean`, `Bridge.lean`). It makes no claim for $u = 5$ (in particular $10^5$), parallel classes, uniqueness, priority, human peer review, or end-to-end formal verification; see [spectrum/VERIFY.md](spectrum/VERIFY.md) for the exact trust boundaries.

## No 5-GDD of type $2^{15}$ exists

On 30 points, **41 is the maximum number of groups of five with no repeated pair**, equivalently $A(30,8,5)=41$. With 42 groups, each person would meet 28 others and miss exactly one partner. The 15 missing pairs would form the groups of a 5-GDD of type $2^{15}$.

The [computer-assisted proof](type-2-15/PROOF.md) rules this out. Lean 4.9.0 reduces the problem to 29 cases. Two separately written C++ programs exclude all 29 cases outside Lean. The [reproduction guide](type-2-15/) includes Bluskov's example attaining 41, both checks and their limitations. There has been no human peer review.

## A 5-GDD of type 3^65

Take 195 people in 65 teams of three. They can be seated in 1,872 groups of five so that any two people from different teams sit together exactly once, and two teammates never sit together. Everyone sits in 48 groups.

In design-theory terms: **there exists a group divisible design with block size 5 and index 1 of type $3^{65}$.** It has 195 points, 65 groups of size 3 and 1,872 blocks.

The folder [type-3-65/](type-3-65/) holds the 13-row recipe, all 1,872 blocks, a proof and the programs that check them.

### Why this case

A. D. Forbes, [Group divisible designs with block size five](https://arxiv.org/abs/2202.13911), *Australasian Journal of Combinatorics* 87(1) (2023), 1–11, proves in Theorem 1.2 that the necessary conditions for a 5-GDD of type $g^u$ are sufficient, apart from four types that do not exist ($2^5$, $2^{11}$, $3^5$, $6^5$) and a list of possible exceptions. The list contains "$g = 3$ and $u = 65$", and that is its only entry with $g = 3$. The same case is in the earlier list of H. Wei and G. Ge, Some more 5-GDDs, 4-frames and 4-RGDDs, *Discrete Mathematics* (2014), [doi:10.1016/j.disc.2014.07.014](https://doi.org/10.1016/j.disc.2014.07.014), quoted as Theorem 1.1 in Forbes's paper. The design here is of exactly that type.

### The construction

Points are the numbers 0 to 194. Write $A(i) = i$ and $B(i) = 96 + i$ for $0 \le i < 96$, with $i$ taken modulo 96. The groups are $\{L(i), L(i+32), L(i+64)\}$ for each layer $L \in \{A, B\}$ and $0 \le i < 32$, together with $\{192, 193, 194\}$.

Let $T$ add one to the index in both layers, fix 192 and exchange 193 and 194. Let $S$ exchange the two layers. [recipe.txt](type-3-65/recipe.txt) has 13 starter blocks:

```text
 1     0  48  96 144 192
 2   111 179 165 107 180
 3    78  82  97 159 110
 4    27  82  55  69 137
 5    28  86   5  52 165
 6    88  87 108 163 193
 7     0 131 190 100 161
 8     0  39 138 140 147
 9     0 103 125 143 146
10     0   5 114 126 134
11     0  11  97 123 133
12     0  16 118 135 168
13     0  45 105 130 149
```

Take the first 48 shifts $T^j$ of row 1, all 96 shifts of rows 2 to 13, and all 96 shifts of the image under $S$ of rows 7 to 13. That gives $48 + 19 \times 96 = 1{,}872$ blocks, listed in [blocks.txt](type-3-65/blocks.txt).

[PROOF.md](type-3-65/PROOF.md) proves by the method of differences that these blocks form the design. The proof can be followed by hand from the 13 rows.

### What is checked

- [check.py](type-3-65/check.py) reads `blocks.txt` and tests all 18,915 pairs of points: the 18,720 pairs from different groups occur exactly once and the 195 pairs inside a group never occur. [generate.py](type-3-65/generate.py) rebuilds `blocks.txt` from `recipe.txt`, and [test.py](type-3-65/test.py) compares the two, checks the tables printed in the proof and feeds the checker damaged files.
- [verify_independent.py](type-3-65/verify_independent.py) was written separately from the definition, without the code above. It parses `blocks.txt` strictly, tests every pair, works out the 65 groups from the blocks alone (the pairs that never occur form 65 disjoint triangles) and compares them with the stated groups. It expands the recipe with its own reading of the rule and compares the result with `blocks.txt`, recomputes the difference argument from the 13 rows, compares the tables printed in `PROOF.md`, and rejects 858 damaged or malformed inputs.
- [Design.lean](type-3-65/Design.lean) (Lean 4.8.0, no Mathlib) builds the blocks from the 13 rows and proves two things. `Seating.existence` states the definition directly and is proved by `native_decide`, so it relies on the axiom `Lean.ofReduceBool`. `Seating.encoded` is proved by kernel evaluation (`decide`, axiom `propext` only); it checks an encoding of the pairs as bits of one large number, and `PROOF.md` explains why that encoding means every pair occurs exactly once.
- [IndependentCheck.lean](type-3-65/IndependentCheck.lean) (Lean 4.8.0, no Mathlib) was also written separately. It proves by `native_decide` that the sorted list of all pairs inside blocks, with repetition, equals the list of all pairs of points from different groups.

### Reproduction

In `type-3-65/`, with Python 3.9 or later:

```text
python verify_independent.py --selftest
python check.py
python -B test.py
```

With [Lean 4.8.0](https://github.com/leanprover/lean4/releases/tag/v4.8.0):

```text
lean -s 65536 Design.lean
lean IndependentCheck.lean
```

`SHA256SUMS.txt` lists the SHA-256 of the recipe, the blocks, the proof and the six programs. `blocks.txt` has SHA-256 `e748eb6fa51219df02ef1fd2dd17b5f3562d9a2ea34b42204e229d1822a6bd60`.

### Limitations

- The claim is the existence of this one design. Nothing is claimed about resolvability or about any other type. That Forbes's Theorem 1.2 then has no open case with $g = 3$ is his theorem combined with this design; his paper was not re-verified here.
- No claim of priority. On 18 December 2026 we searched arXiv (the last twelve months and Forbes's papers), Forbes's [supplement of direct constructions](https://arxiv.org/abs/2211.14124), works citing the papers above (OpenAlex, Crossref), zbMATH Open (titles and keywords, 2022 to 2026), Zenodo and GitHub, and found no earlier construction. MathSciNet was not searched, and some possibly related papers were seen only as abstracts. If you know of an earlier construction, please open an issue.
- The Lean files contain the 13 rows themselves and do not read `recipe.txt` or `blocks.txt`. The Python programs are what tie the text files to the recipe.
- Every Lean theorem here except `Seating.encoded` is proved by `native_decide` and so trusts Lean's compiled evaluator. `Seating.encoded` does not, but it checks an encoded statement whose meaning is argued in prose.
- There has been no human peer review.

## 5-GDDs of types 2^95 and 2^115

Take 190 people in 95 pairs of partners. They can be seated in 1,786 groups of five so that any two people who are not partners sit together exactly once, and partners never sit together. Everyone sits in 47 groups. The same can be done for 230 people in 115 pairs of partners, with 2,622 groups of five and 57 groups for each person.

In design-theory terms: **there exist group divisible designs with block size 5 and index 1 of types $2^{95}$ and $2^{115}$.** Put differently, the complete graphs $K_{190}$ and $K_{230}$ with a perfect matching removed can each be split into copies of $K_5$.

The folders [type-2-95/](type-2-95/) and [type-2-115/](type-2-115/) hold, for each design, all of its blocks, the recipe with a proof, and the programs that check them.

### Why these cases

Among the possible exceptions of Forbes's Theorem 1.2 (pages 2 and 3 of the journal version) is "$g = 2$ and $u \in \{15, 75, 95, 115\}$". The two designs here are of types $2^{95}$ and $2^{115}$. A design of type $2^{75}$ is in the Zenodo record named under Credit. For the nonexistence proof for type $2^{15}$, see [type-2-15/](type-2-15/).

### The constructions

In both designs the points are the numbers 0 to $2n - 1$, with $n = 95$ or $115$, and the groups are the pairs $\{i, i+n\}$ for $0 \le i < n$.

Both follow one plan. Set aside some special points that carry a smaller design of the same kind. On the other, ordinary, points take some blocks of five, and arrange all remaining pairs of ordinary points that are not partners into parallel classes of blocks of four, as many classes as there are special points. Then add a different special point to every block of each class.

- **Type $2^{95}$.** There are 42 special points with a 5-GDD of type $2^{21}$ (84 blocks, from four starter rows modulo 21). The 148 ordinary points form four layers of 37. Four starter blocks of five give 148 blocks, and seven starter rows of four, moved by a group of order six and all shifts modulo 37, give 42 parallel classes of 37 fours. In all $84 + 148 + 42 \times 37 = 1{,}786$ blocks, listed in [blocks95.txt](type-2-95/blocks95.txt).
- **Type $2^{115}$.** There are 50 special points with a 5-GDD of type $2^{25}$ (120 blocks). The 180 ordinary points are written as four layers of $\mathbb{Z}_5 \times \mathbb{Z}_9$. They carry 252 blocks of five and 50 parallel classes of 45 fours. Two classes come from starter rows. The other 48 come from 36 classes built over the field of nine elements: 33 are used whole, and three are each split into five parts that are completed with fours lying inside one layer. In all $120 + 252 + 50 \times 45 = 2{,}622$ blocks, listed in [blocks115.txt](type-2-115/blocks115.txt).

[PROOF95.md](type-2-95/PROOF95.md) and [PROOF115.md](type-2-115/PROOF115.md) give the full recipes with every starter row, and prove by the method of differences that the blocks form the designs.

### What is checked

In each folder, with $n$ standing for 95 or 115:

- `verify<n>.py` reads `blocks<n>.txt` and counts every pair of points directly: for $n = 95$ the 17,860 pairs of non-partners occur exactly once and the 95 pairs of partners never occur; for $n = 115$ the numbers are 26,220 and 115. Run with `--test` it also rejects damaged copies of the file (311 and 451 of them). `generate<n>.py` rebuilds `blocks<n>.txt` from the recipe, and `test<n>.py` checks the difference lists and parallel classes of the proof and that the rebuilt file is the same byte for byte.
- `check_gdd.py` (the same file in both folders) was written separately from the definition, without the code above. It parses the file strictly, checks labels, block sizes and repeated blocks, and counts all 17,955 or 26,335 pairs of points with no use of symmetry. Its self-test rejects 495 damaged or malformed copies of each file and accepts two relabelled copies that are still valid.
- `rebuild_check.py` was written separately from the prose of the proof alone, without reading `generate<n>.py`. It rebuilds the design, checks it from the definition, and finds exactly the same set of blocks as `blocks<n>.txt`. It also confirms the smaller design on the special points and that every class of fours covers each ordinary point once.
- `proofcheck.py`, also written separately, recomputes each table and statement that the proof relies on.
- `Design<n>.lean` (Lean 4.9.0, no Mathlib) builds the blocks from the recipe and proves two statements by `native_decide`. `schedule<n>` checks the number of blocks, their sizes and labels, and the count of every ordered pair of points. `finiteCertificate` checks an encoding of the pairs as bits of one large number; the proof file explains why that encoding means every pair occurs exactly once.

### Reproduction

In `type-2-95/`, with Python 3 (run here with Python 3.13):

```text
python -B check_gdd.py --selftest 95 blocks95.txt
python -B rebuild_check.py
python -B proofcheck.py
python -B verify95.py --test
python -B test95.py
```

With [Lean 4.9.0](https://github.com/leanprover/lean4/releases/tag/v4.9.0):

```text
lean -s 65536 Design95.lean
```

In `type-2-115/` the commands are the same with 115 in place of 95.

Each folder's `SHA256SUMS.txt` lists the SHA-256 of the blocks, the proof and the programs. `blocks95.txt` has SHA-256 `3d5b34b5a47f4c0a77b7106fbdd5f2c8cf0d1d47adc82a06d177260831f04001` and `blocks115.txt` has `fb87cdcfb1c945a0c3e91102ab6f40d10cff6f053bc5f0c146b377a01bf5755d`.

### Limitations

- The claim is the existence of these two designs. These two constructions make no claim about other types or about resolvability. Forbes's paper was not re-verified here.
- No claim of priority. On 19 December 2026 we read Forbes's theorem again in the journal and on arXiv, and searched arXiv (by date, and Forbes's papers), his [supplement of direct constructions](https://arxiv.org/abs/2211.14124), works citing his paper (OpenAlex), the web and GitHub for these two types and for the matching packings of pairs by blocks of five on 190 and 230 points. We found no earlier construction. MathSciNet, zbMATH and Google Scholar were not searched this time, and several older papers on packings with block size five were seen only as citations. If you know of an earlier construction, please open an issue.
- The Lean files contain the recipes themselves and do not read `blocks<n>.txt`. We compared the list of blocks that Lean builds with each text file, row by row, and they agree, but that comparison is outside the Lean proofs. The Python programs are what tie the text files to the recipes.
- Both Lean theorems in each file are proved by `native_decide` and so trust Lean's compiled evaluator. They are computations on the list of blocks, not statements about a library definition of a group divisible design, and the meaning of `finiteCertificate` is argued in prose.
- The written proofs are short and dense. Every table and statement in them was recomputed by program, but they have not been read line by line by a person; the direct pair counts are what the claim rests on.
- There has been no human peer review.

## Eleven groups: types 14^11, 18^11, 22^11, 26^11, 38^11 and 58^11

Split $11g$ people into eleven equal teams of size $g$. They can be seated in $11g^2/2$ groups of five so that any two people from different teams sit together exactly once, and teammates never sit together, for every $g \in \{14, 18, 22, 26, 38, 58\}$.

In design-theory terms: **there exists an index-one 5-GDD of type $g^{11}$ for each $g \in \{14, 18, 22, 26, 38, 58\}$.**

The folder [eleven-groups/](eleven-groups/) holds all six designs together (35,684 blocks in total), their compact recipes, written difference and geometric proofs, independent Python verifiers, and pure-kernel Lean 4.9.0 proofs.

### Why these cases

Theorem 1.2 of Forbes (2023), pp. 2–3, lists $g \in \{14, 18, 22, 26, 38, 58\}$ as the only remaining possible exceptions for $u = 11$ (with $2^{11}$ a known definite exception).

- **Prior art for $22^{11}$.** Type $22^{11}$ already has a direct construction in Chi Hung Alan Ling, [Pairwise Balanced Designs and Related Codes](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content#page=115), University of Waterloo PhD thesis (1996), Chapter 3, Lemma 88, pp. 101–102. Both Ling's 1996 design (`ling.py`) and an alternate reflected-product design (`22.txt`, `blocks22.txt`) are included and verified in [eleven-groups/](eleven-groups/), with no new existence claim for $22^{11}$.
- **Newly constructed cases.** The five newly constructed designs claimed here are $14^{11}$, $18^{11}$, $26^{11}$, $38^{11}$, and $58^{11}$.
- **Conditional corollary.** Assuming Forbes (2023), Theorem 1.2 (including the known nonexistence of $2^{11}$), an index-one 5-GDD of type $g^{11}$ exists for positive integer $g$ if and only if $g$ is even and $g \ge 4$.

### The constructions

Labels are $0$ to $11g - 1$, and the eleven groups are always the residue classes modulo 11.

- **Types $14^{11}$ and $18^{11}$ ([PROOF.md](eleven-groups/PROOF.md)).** Two cyclic layers of size $n = 11g/2$ ($n = 77$ or $99$): four balanced starters plus five or seven starters paired with their layer exchanges, translated modulo $n$ to yield 1,078 and 1,782 blocks (`blocks14.txt`, `blocks18.txt`).
- **Type $22^{11}$ ([LING.md](eleven-groups/LING.md)).** Ling's 1996 cyclic construction (`ling.py`) plus an alternate reflected-product construction over $\mathbb{Z}_{11} \times \mathbb{Z}_{11}$ (`22.txt`, `blocks22.txt`), 2,662 blocks.
- **Type $26^{11}$ ([REFLECTED.md](eleven-groups/REFLECTED.md)).** Two layers indexed by $\mathbb{Z}_{11} \times \mathbb{Z}_{13} \cong \mathbb{Z}_{143}$: four core starters plus eleven starters paired with their layer-swapping negation $(l, i, j) \mapsto (1 - l, i, -j)$ (`26.txt`), translated by all 143 shifts to give 3,718 blocks (`blocks26.txt`).
- **Type $38^{11}$ ([BINARY.md](eleven-groups/BINARY.md)).** Each team has 32 ordinary points $(t, p, v) \in \mathbb{Z}_{11} \times \mathbb{Z}_2 \times \mathbb{Z}_2^4$ and six extra points $[t, h, p]$. Six seed rows (`38.txt`) under an order-five symmetry (multiplying teams by 4 and cycling parity-extended 4-bit words) give 22 starters, translated by all 352 elements of $\mathbb{Z}_{11} \times \mathbb{Z}_2 \times \mathbb{Z}_2^4$ (7,744 blocks), completed by a 198-block six-row fill on the extra points (7,942 blocks total, `blocks38.txt`).
- **Type $58^{11}$ ([PLANE.md](eleven-groups/PLANE.md)).** Delete two hyperovals meeting in three points from $\mathrm{PG}(2,8)$ to obtain a $\{5,7,9\}$-GDD of type $8^2 6^7$, then inflate by Wilson's Fundamental Construction using grids of sizes 5, 7, 9 and fills of sizes 6, 8 (adapting Ling 1996, Chapter 3, Lemmas 5, 17, and 89, with three seeds of the 6-row fill recomputed by exact cover) to give 18,502 blocks (`blocks58.txt`).

### What is checked

- [verify_all.py](eleven-groups/verify_all.py) regenerates all six expanded block files (35,684 blocks), checks all six SHA-256 digests, verifies the printed difference tables for 26 and 38, exhaustively checks every pair via `check.py`, and rejects 188 damaged inputs (including replication-preserving teammate swaps). `ling.py`, `test.py`, and `test58.py` check Ling's $22^{11}$ and the individual ingredients.
- [gemini_verify.py](eleven-groups/gemini_verify.py) (for 14, 18, both 22 designs, and 58) and [gemini_verify_26_38.py](eleven-groups/gemini_verify_26_38.py) (for 26 and 38) were written independently from scratch from the definitions and written proofs without importing finder code. They strictly parse all seed and block files, independently regenerate all 35,684 blocks byte for byte, check every orbit/difference table and prose claim, exhaustively check all 356,840 eligible cross-team pairs and 34,716 teammate pairs, cross-check the Lean constants against disk, and reject 226 damaged or malformed inputs (112 + 114).
- **Pure-kernel Lean 4.9.0 proofs (no `native_decide`, no `Lean.ofReduceBool`, no `sorry`, no Mathlib).** [GeminiVerify.lean](eleven-groups/GeminiVerify.lean) proves `exists_5gdd_14`, `exists_5gdd_18`, and `exists_5gdd_58`, and [GeminiVerify26_38.lean](eleven-groups/GeminiVerify26_38.lean) independently proves `exists_5gdd_26` and `exists_5gdd_38`, directly against the `Is5GDD` definition with axioms `[propext, Quot.sound, Classical.choice]`. [Complete.lean](eleven-groups/Complete.lean) imports `GeminiVerify` and gives the finder's pure-kernel proofs for Ling's 22, 26, and 38 with the same three standard axioms. (Earlier optional `native_decide` files `Design.lean` and `Plane58.lean` referenced by `PROOF.md` and `PLANE.md` are also included.)

### Reproduction

In `eleven-groups/`, with Python 3.10 or later (standard library only):

```text
python -B gemini_verify.py
python -B gemini_verify_26_38.py
python -B verify_all.py
python -B ling.py
```

With [Lean 4.9.0](https://github.com/leanprover/lean4/releases/tag/v4.9.0):

```text
lean -o GeminiVerify.olean GeminiVerify.lean
lean GeminiVerify26_38.lean
LEAN_PATH=. lean -s 32768 -M 1800 Complete.lean
```

In PowerShell, set `$env:LEAN_PATH = (Get-Location).Path` before running `Complete.lean`. `eleven-groups/SHA256SUMS.txt` lists the SHA-256 of every file in the folder. The expanded LF block files have SHA-256 digests:

- `blocks14.txt`: `992a0c8d3b14eed0ab49d22f036dd6fd3dc3b198a6ee362601c30b1938d6a20c`
- `blocks18.txt`: `ac65091d79716ca07125acf1389b1e2eb2a66900dac5b013cd43417020a8f795`
- `blocks22.txt`: `1dd82f1557034d1d71e1d822faa19f71ed2459e3313da85babfd2adc1e04893e`
- `blocks26.txt`: `6d04d8a74bd522682ee0bb08e23cacc66b03f439fb7782f137cc9382936dbff4`
- `blocks38.txt`: `da954b969260206eda0f597e739f6aec04335b2272b852c2de8b8a62befaefd4`
- `blocks58.txt`: `4f6f21d87b24482d9fc15ddc65b006f30dc94e5c2893859d56df60ceab6655a2`

### Limitations

- The unconditional claims are direct existence for the five newly constructed cases ($14^{11}, 18^{11}, 26^{11}, 38^{11}, 58^{11}$) together with verification of Ling's known $22^{11}$ and an alternate $22^{11}$. Nothing is claimed about resolvability, nonisomorphism, $u = 15$, or any other type. The conditional corollary settling all positive $g$ for $u = 11$ depends on Forbes (2023), Theorem 1.2 and the known nonexistence of $2^{11}$, neither of which is reproved here.
- No claim of priority. On 18–19 December 2026 we re-read Forbes's paper in the journal and on arXiv, checked his [supplement of direct constructions](https://arxiv.org/abs/2211.14124), Ling (1996), Du and Huang (2024, `doi:10.12677/pm.2024.141034`), Greig (2000), Forbes's ORCID publication list, OpenAlex citing works and recent 5-GDD records, CrossRef, arXiv (2022–2026), Zenodo, and GitHub. We confirmed Ling (1996) Lemma 88 for $22^{11}$ and found no earlier construction for $14^{11}, 18^{11}, 26^{11}, 38^{11},$ or $58^{11}$. MathSciNet, zbMATH, older paywalled proceedings, and non-English or unpublished theses were not exhaustively searched; as the $22^{11}$ thesis finding illustrates, an earlier construction could exist. If you know of one, please open an issue.
- The Lean 4 files prove existence from embedded seed constants rather than reading the `.txt` files from disk, and prove the finite cases individually rather than the conditional spectrum corollary. The Python verifiers cross-check the embedded constants against the disk seed and block files outside Lean's kernel.
- There has been no human peer review.

## Groups of ten: types 10^7, 10^27, 10^39 and 10^47, and type 50^27

Split $10u$ people into $u$ teams of ten. For $u = 7$, $27$, $39$ and $47$ they can be seated in groups of five so that any two people from different teams sit together exactly once, and teammates never sit together. That takes 210, 3,510, 7,410 and 10,810 groups of five. The same can be done for 27 teams of fifty, with 87,750 groups of five.

In design-theory terms: **there exist index-one 5-GDDs of types $10^{7}$, $10^{27}$, $10^{39}$, $10^{47}$ and $50^{27}$.**

The folder [groups-of-ten/](groups-of-ten/) holds all five designs (109,690 blocks in total), their recipes, written proofs, the programs that check them and Lean 4.9.0 proofs.

### Why these cases

Theorem 1.2 of Forbes (2023), pp. 2–3, lists "$g = 10$ and $u \in \{5, 7, 27, 39, 47\}$" and "$g = 50$ and $u = 27$" among its possible exceptions. The five designs here are of exactly those types, apart from $10^5$, which is not addressed here. Assuming Forbes's Theorem 1.2, type $10^5$ is then the only undecided type with groups of size ten, and no type with groups of size fifty is left undecided.

### The constructions

Labels are $0$ to $gu - 1$, and the groups are always the residue classes modulo $u$.

- **Type $10^{27}$ ([PROOF.md](groups-of-ten/PROOF.md)).** Two layers of $\mathbb{Z}_{135}$. Fifteen starter rows ([start27.txt](groups-of-ten/start27.txt)), together with the images of rows 5 to 15 under the layer exchange $(l, x) \mapsto (1 - l, 109x)$, are translated by all 135 shifts: $26 \times 135 = 3{,}510$ blocks. The proof is a difference count that can be followed by hand from the fifteen rows.
- **Type $50^{27}$ ([PROOF.md](groups-of-ten/PROOF.md)).** Forbes's Lemma 2.1 with factor five, written out: every point becomes five copies and every block of the design above is replaced by 25 blocks, one for each line $j = a + bi$ over the field of five elements. That gives $25 \times 3{,}510 = 87{,}750$ blocks. This type follows at once from $10^{27}$ by that published lemma.
- **Type $10^{7}$ ([CONSTRUCTION.md](groups-of-ten/CONSTRUCTION.md)).** Sixty points are the elements of $A_4 \times C_5$, and six groups are the left cosets of a subgroup of order ten. The 60 translates of one set of five, and the 150 distinct translates of three sets of four, cover each pair from different cosets once. A table arranges the 150 fours into ten partitions of the sixty points, and each partition receives one point of the seventh group: $60 + 150 = 210$ blocks.
- **Types $10^{39}$ and $10^{47}$ ([CONSTRUCTION.md](groups-of-ten/CONSTRUCTION.md)).** Take $m = 5$ or $6$ clusters of six groups and $s = 9$ or $11$ special groups. Each cluster, with the first special group, carries the seven-group design above. The special groups carry a 5-GDD of type $10^9$ (eight starter rows, given in the file; that type is not on Forbes's list) or the 5-GDD of type $10^{11}$ of Chi Hung Alan Ling, [Pairwise Balanced Designs and Related Codes](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content#page=86), University of Waterloo PhD thesis (1996), Lemma 18. Between clusters, fours covering each pair from different clusters once are arranged into $10(s - 1)$ partitions of the $60m$ ordinary points, built over the fields of four and five elements, and each partition receives one of the remaining special points. In all $5 \times 210 + 360 + 80 \times 75 = 7{,}410$ and $6 \times 210 + 550 + 100 \times 90 = 10{,}810$ blocks.

### What is checked

- [verify_independent.py](groups-of-ten/verify_independent.py) was written separately from the definition and from the prose of the two proof files, and imports none of the other programs. For each of the five block files it counts every pair of points in a full table (910,575 pairs for $50^{27}$). It does not assume the groups: the pairs that never occur must form exactly $u$ disjoint sets of $g$ points, which are then compared with the residue classes modulo $u$. It rebuilds all five designs with its own reading of the written recipes and finds exactly the same sets of blocks as the text files. It also recomputes the difference tally for 27 groups, checks that every block of type $10^{27}$ has exactly 25 lifts in type $50^{27}$ and that they form a transversal design, checks the two special fills alone, and confirms that the 39- and 47-group files consist of the seven-group design on each cluster, the fill, and partitions into fours that cover each pair from different clusters once. It rejects seven damaged copies of each file, among them a swap of two people between blocks that keeps every person's total.
- [test_all.py](groups-of-ten/test_all.py), with [check.py](groups-of-ten/check.py), [seven.py](groups-of-ten/seven.py), [generate.py](groups-of-ten/generate.py), [combine.py](groups-of-ten/combine.py) and [verify27.py](groups-of-ten/verify27.py), checks the ingredients of each construction, regenerates the five files byte for byte, counts every pair directly and rejects five damaged copies of each file.
- **Lean 4.9.0 proofs checked by the kernel (no `native_decide`, no `sorry`, no Mathlib).** [Design27.lean](groups-of-ten/Design27.lean) proves `exists_5gdd` for type $10^{27}$, [Inflation.lean](groups-of-ten/Inflation.lean) proves `exists_50` for type $50^{27}$ from it, and [Seven.lean](groups-of-ten/Seven.lean) proves `exists_seven` for type $10^7$. Each states the definition directly and depends only on the axioms `[propext, Quot.sound, Classical.choice]`.
- [Expansion.lean](groups-of-ten/Expansion.lean) checks types $10^{39}$ and $10^{47}$, and a second generation of $50^{27}$, by `native_decide`. [Compare.lean](groups-of-ten/Compare.lean) compares the blocks that Lean builds with the five text files.

### Reproduction

In `groups-of-ten/`, with Python 3.9 or later (standard library only; run here with Python 3.13):

```text
python -B verify_independent.py
python -B test_all.py
```

With [Lean 4.9.0](https://github.com/leanprover/lean4/releases/tag/v4.9.0):

```text
lean -s 32768 -M 1600 -o Design27.olean Design27.lean
LEAN_PATH=. lean -s 32768 -M 1600 -o Inflation.olean Inflation.lean
LEAN_PATH=. lean -s 65536 -M 2000 -o Seven.olean Seven.lean
LEAN_PATH=. lean -s 65536 -M 1600 -o Expansion.olean Expansion.lean
LEAN_PATH=. lean -s 32768 -M 1600 --run Compare.lean
```

In PowerShell, set `$env:LEAN_PATH = (Get-Location).Path` instead. `groups-of-ten/SHA256SUMS.txt` lists the SHA-256 of every other file in the folder. The block files have SHA-256 digests:

- `blocks10-7.txt`: `0836998a6fdf6de8ddf28a34d2541a6b95959d1d93f7721d7be7ec34166fe029`
- `blocks10-27.txt`: `a89711c3a2c9aa5bd55b94fa2aa389f369d928f6426e7c8d23dfa9bac809af90`
- `blocks10-39.txt`: `b43aac87e020a466dfbfc80be767fd8b8686c89be4ec77ddcac121afb6425c92`
- `blocks10-47.txt`: `3dfa484239b328c543f6a2388cebc74f73be0187c1e8c8fa4f90206b4ebc333e`
- `blocks50-27.txt`: `8c7d6c27b2223eca136e9e7bfcf4ee44cfab767999fe2c089614e1efacdc5c2d`

### Limitations

- The claims are the existence of these five designs. Nothing is claimed about type $10^5$, about any other type, or about resolvability or classification of the designs. The remark that $10^5$ is the only undecided type with groups of size ten depends on Forbes (2023), Theorem 1.2, which was not re-verified here.
- Type $50^{27}$ is a direct consequence of type $10^{27}$ by Forbes's Lemma 2.1 and is not a separate discovery. Types $10^{39}$ and $10^{47}$ are built from the $10^7$ design here, and $10^{47}$ also from Ling's $10^{11}$. Each block file is nevertheless checked pair by pair on its own.
- No claim of priority. On 19 December 2026 we re-read Forbes's theorem in the journal and on arXiv, and searched arXiv (by date, for 5-GDDs, and Forbes's papers), his [supplement of direct constructions](https://arxiv.org/abs/2211.14124), Ling (1996), Du and Huang (2024, `doi:10.12677/pm.2024.141034`), works citing Forbes's papers (OpenAlex), Crossref, Zenodo, the web and GitHub. We found no earlier construction of any of the five types. MathSciNet, zbMATH, older paywalled proceedings, and non-English or unpublished theses were not exhaustively searched, so an earlier construction could exist. If you know of one, please open an issue.
- The Lean files prove existence from embedded data and do not read the text files. `Compare.lean` and the Python programs tie the embedded data to the files, outside Lean's kernel. `Seven.lean` checks the 210 blocks themselves, not their derivation from the group; the Python programs check that derivation. The Lean checks of $10^{39}$ and $10^{47}$ use `native_decide` and so trust Lean's compiled evaluator.
- The written proofs are short and dense. Every table and statement that the constructions rely on was recomputed by program, and the direct pair counts are what the claims rest on.
- There has been no human peer review.

## Credit

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. The research and code were produced autonomously by Multitude, an AI research system.

- **Type $12^5 4^1$.** Gemini found the design and wrote the Lean proof. GPT independently checked the design and wrote the construction and replay script. A separate Gemini session wrote the independent verifier and checked the construction.
- **Spectrum for $u \ge 6$ ([spectrum/](spectrum/)).** GPT prepared the combined theorem synthesis, manifest, `verify.py`, `sources.py`, `audit.py`, `Spectrum.lean`, and `Bridge.lean`. Gemini independently verified the statement, live sources, $2^{11}$ determinant, all 27 positive witnesses and 274 negative controls (`check_independent.py`), audited the Lean proofs and both $2^{15}$ C++ implementations, and replayed Lean 4.9.0 and both $2^{15}$ exhaustive searches from scratch.
- **Type $2^{15}$.** GPT developed the nonexistence argument, the Lean reduction and the first search. Gemini independently checked the result with a second implementation of the search.
- **Type $3^{65}$.** GPT found the design by computer search and wrote the proof, `generate.py`, `check.py`, `test.py` and `Design.lean`. Claude then checked the result independently, wrote `verify_independent.py` and `IndependentCheck.lean`, and prepared the package.
- **Types $2^{95}$ and $2^{115}$.** GPT found both designs by computer search and wrote the proofs, `generate<n>.py`, `verify<n>.py`, `test<n>.py` and `Design<n>.lean`. Claude then checked both results independently, wrote `check_gdd.py`, `rebuild_check.py` and `proofcheck.py`, and prepared the package.
- **Eleven groups ($14^{11}, 18^{11}, 22^{11}, 26^{11}, 38^{11}, 58^{11}$).** GPT constructed the five new designs ($14^{11}, 18^{11}, 26^{11}, 38^{11}, 58^{11}$) and an alternate $22^{11}$, confirmed Ling's 1996 construction for $22^{11}$, and wrote the proofs, generators, `verify_all.py`, and `Complete.lean`. Gemini independently verified all six designs from scratch in Python (`gemini_verify.py`, `gemini_verify_26_38.py`) and in pure-kernel Lean 4 (`GeminiVerify.lean`, `GeminiVerify26_38.lean`), re-checked prior art, and prepared the package.
- **Groups of ten ($10^{7}, 10^{27}, 10^{39}, 10^{47}$) and $50^{27}$.** GPT found the designs by computer search and wrote the proofs, the generators, `check.py`, `verify27.py`, `test_all.py` and the Lean files. Claude then checked all five designs independently, wrote `verify_independent.py`, re-checked prior art and prepared the package.
- **Fifteen groups of 14.** GPT found the $A_5 \times \mathbb{Z}_7$ exact-cover construction and wrote the generator, proof, original Node check, and Lean file. Gemini independently checked all pairs in C++17, Python, and JavaScript before reading the original code, rebuilt the design from scratch from the written proof, re-ran Lean, re-checked live sources and prior art, and prepared the package.
- **Fifteen groups of 18.** Claude found the design and wrote the generator and first checker. GPT independently regenerated and checked the blocks, wrote the proof and Lean verification, and prepared the package.
- **Fifteen groups of 22.** Gemini found the construction and wrote the generator, proof draft and first checks. GPT independently checked every pair, rebuilt the list, revised the proof and prepared the package.
- **Fifteen groups of 26.** GPT found the design by computer search and wrote the proof and Lean verification. Claude independently regenerated and checked the blocks, wrote `audit26.py` and `audit26.mjs`, re-checked prior art and prepared the package.
- **Fifteen groups of 38.** Gemini found the construction and wrote the generator, proof draft and first checks. GPT independently checked every pair, rebuilt the list, revised the proof and prepared the package.
- **Fifteen groups of 74.** GPT found a pairwise balanced design on 75 points with block sizes 5 and 7, built this case from it using Forbes’s Lemma 2.2, and wrote the generator, proof and Lean checks. Claude independently checked all pairs in Python and JavaScript, rebuilt the design, re-checked prior art and prepared the package.
- **Fifteen groups of 82.** Gemini found the 82-row master and wrote the construction, proof and first checks. GPT independently checked all pairs, rebuilt the design, expanded the proof and prepared the package.
- **Fifteen groups of 86.** GPT constructed this case from a truncated $\mathrm{TD}(6,8)$ with two points per cell, found explicit five- and six-row holey grids, and wrote the generator, original checker, proof and Lean checks. Gemini independently checked all pairs in Python and JavaScript before reading the original code, rebuilt the design from scratch verifying every ingredient, re-checked the Lean verification and prior art, and prepared the package.
- **Fifteen groups of 94.** Claude constructed this case from the size-18 design using Forbes’s Lemma 2.2 and wrote the original builder. GPT independently verified the list, regenerated the construction and prepared the proof, Lean checks and package.
- **Fifteen groups of 58.** GPT constructed this case from the public 58-row geometry using Forbes’s Lemma 2.2, found explicit 7-row and 9-row 15-column grids, and wrote the builder, proof and Lean checks. Gemini independently verified the list in Python and JavaScript, regenerated the construction from scratch, re-checked prior art and prepared the package.

Designs of types $2^{75}$, $6^{35}$ and $6^{95}$ from the same project are on Zenodo: [10.5281/zenodo.25340525](https://doi.org/10.5281/zenodo.25340525) and [10.5281/zenodo.25366174](https://doi.org/10.5281/zenodo.25366174).

The code and data are under the [MIT License](LICENSE).
