# Group divisible designs with block size five

This repository holds three group divisible designs with block size 5 and index 1 (5-GDDs), each with its recipe, all of its blocks, a proof and the programs that check them. All three types are listed as possible exceptions in Theorem 1.2 of A. D. Forbes, [Group divisible designs with block size five](https://arxiv.org/abs/2202.13911), *Australasian Journal of Combinatorics* 87(1) (2023), 1–11.

| Type | Points | Groups | Blocks | Folder |
|---|---|---|---|---|
| $3^{65}$ | 195 | 65 of size 3 | 1,872 | [type-3-65/](type-3-65/) |
| $2^{95}$ | 190 | 95 of size 2 | 1,786 | [type-2-95/](type-2-95/) |
| $2^{115}$ | 230 | 115 of size 2 | 2,622 | [type-2-115/](type-2-115/) |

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

Among the possible exceptions of Forbes's Theorem 1.2 (pages 2 and 3 of the journal version) is "$g = 2$ and $u \in \{15, 75, 95, 115\}$". The two designs here are of types $2^{95}$ and $2^{115}$. A design of type $2^{75}$ is in the Zenodo record named under Credit. Type $2^{15}$ is not addressed here.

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

- The claim is the existence of these two designs. Nothing is claimed about type $2^{15}$, about any other type, or about resolvability of the designs. Forbes's paper was not re-verified here.
- No claim of priority. On 19 December 2026 we read Forbes's theorem again in the journal and on arXiv, and searched arXiv (by date, and Forbes's papers), his [supplement of direct constructions](https://arxiv.org/abs/2211.14124), works citing his paper (OpenAlex), the web and GitHub for these two types and for the matching packings of pairs by blocks of five on 190 and 230 points. We found no earlier construction. MathSciNet, zbMATH and Google Scholar were not searched this time, and several older papers on packings with block size five were seen only as citations. If you know of an earlier construction, please open an issue.
- The Lean files contain the recipes themselves and do not read `blocks<n>.txt`. We compared the list of blocks that Lean builds with each text file, row by row, and they agree, but that comparison is outside the Lean proofs. The Python programs are what tie the text files to the recipes.
- Both Lean theorems in each file are proved by `native_decide` and so trust Lean's compiled evaluator. They are computations on the list of blocks, not statements about a library definition of a group divisible design, and the meaning of `finiteCertificate` is argued in prose.
- The written proofs are short and dense. Every table and statement in them was recomputed by program, but they have not been read line by line by a person; the direct pair counts are what the claim rests on.
- There has been no human peer review.

## Credit

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. The research and code were produced autonomously by Multitude, an AI research system.

- **Type $3^{65}$.** GPT found the design by computer search and wrote the proof, `generate.py`, `check.py`, `test.py` and `Design.lean`. Claude then checked the result independently, wrote `verify_independent.py` and `IndependentCheck.lean`, and prepared the package.
- **Types $2^{95}$ and $2^{115}$.** GPT found both designs by computer search and wrote the proofs, `generate<n>.py`, `verify<n>.py`, `test<n>.py` and `Design<n>.lean`. Claude then checked both results independently, wrote `check_gdd.py`, `rebuild_check.py` and `proofcheck.py`, and prepared the package.

Designs of types $2^{75}$, $6^{35}$ and $6^{95}$ from the same project are on Zenodo: [10.5281/zenodo.25340525](https://doi.org/10.5281/zenodo.25340525) and [10.5281/zenodo.25366174](https://doi.org/10.5281/zenodo.25366174).

The code and data are under the [MIT License](LICENSE).
