# Group divisible designs with block size five

## A 5-GDD of type 3^65

Take 195 people in 65 teams of three. They can be seated in 1,872 groups of five so that any two people from different teams sit together exactly once, and two teammates never sit together. Everyone sits in 48 groups.

In design-theory terms: **there exists a group divisible design with block size 5 and index 1 of type $3^{65}$.** It has 195 points, 65 groups of size 3 and 1,872 blocks.

The folder [type-3-65/](type-3-65/) holds the 13-row recipe, all 1,872 blocks, a proof and the programs that check them.

## Why this case

A. D. Forbes, [Group divisible designs with block size five](https://arxiv.org/abs/2202.13911), *Australasian Journal of Combinatorics* 87(1) (2023), 1–11, proves in Theorem 1.2 that the necessary conditions for a 5-GDD of type $g^u$ are sufficient, apart from four types that do not exist ($2^5$, $2^{11}$, $3^5$, $6^5$) and a list of possible exceptions. The list contains "$g = 3$ and $u = 65$", and that is its only entry with $g = 3$. The same case is in the earlier list of H. Wei and G. Ge, Some more 5-GDDs, 4-frames and 4-RGDDs, *Discrete Mathematics* (2014), [doi:10.1016/j.disc.2014.07.014](https://doi.org/10.1016/j.disc.2014.07.014), quoted as Theorem 1.1 in Forbes's paper. The design here is of exactly that type.

## The construction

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

## What is checked

- [check.py](type-3-65/check.py) reads `blocks.txt` and tests all 18,915 pairs of points: the 18,720 pairs from different groups occur exactly once and the 195 pairs inside a group never occur. [generate.py](type-3-65/generate.py) rebuilds `blocks.txt` from `recipe.txt`, and [test.py](type-3-65/test.py) compares the two, checks the tables printed in the proof and feeds the checker damaged files.
- [verify_independent.py](type-3-65/verify_independent.py) was written separately from the definition, without the code above. It parses `blocks.txt` strictly, tests every pair, works out the 65 groups from the blocks alone (the pairs that never occur form 65 disjoint triangles) and compares them with the stated groups. It expands the recipe with its own reading of the rule and compares the result with `blocks.txt`, recomputes the difference argument from the 13 rows, compares the tables printed in `PROOF.md`, and rejects 858 damaged or malformed inputs.
- [Design.lean](type-3-65/Design.lean) (Lean 4.8.0, no Mathlib) builds the blocks from the 13 rows and proves two things. `Seating.existence` states the definition directly and is proved by `native_decide`, so it relies on the axiom `Lean.ofReduceBool`. `Seating.encoded` is proved by kernel evaluation (`decide`, axiom `propext` only); it checks an encoding of the pairs as bits of one large number, and `PROOF.md` explains why that encoding means every pair occurs exactly once.
- [IndependentCheck.lean](type-3-65/IndependentCheck.lean) (Lean 4.8.0, no Mathlib) was also written separately. It proves by `native_decide` that the sorted list of all pairs inside blocks, with repetition, equals the list of all pairs of points from different groups.

## Reproduction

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

## Limitations

- The claim is the existence of this one design. Nothing is claimed about resolvability or about any other type. That Forbes's Theorem 1.2 then has no open case with $g = 3$ is his theorem combined with this design; his paper was not re-verified here.
- No claim of priority. On 18 December 2026 we searched arXiv (the last twelve months and Forbes's papers), Forbes's [supplement of direct constructions](https://arxiv.org/abs/2211.14124), works citing the papers above (OpenAlex, Crossref), zbMATH Open (titles and keywords, 2022 to 2026), Zenodo and GitHub, and found no earlier construction. MathSciNet was not searched, and some possibly related papers were seen only as abstracts. If you know of an earlier construction, please open an issue.
- The Lean files contain the 13 rows themselves and do not read `recipe.txt` or `blocks.txt`. The Python programs are what tie the text files to the recipe.
- Every Lean theorem here except `Seating.encoded` is proved by `native_decide` and so trusts Lean's compiled evaluator. `Seating.encoded` does not, but it checks an encoded statement whose meaning is argued in prose.
- There has been no human peer review.

## Credit

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. The research and code were produced autonomously by Multitude, an AI research system. GPT found the design by computer search and wrote the proof, `generate.py`, `check.py`, `test.py` and `Design.lean`. Claude then checked the result independently, wrote `verify_independent.py` and `IndependentCheck.lean`, and prepared this package.

Designs of types $2^{75}$, $6^{35}$ and $6^{95}$ from the same project are on Zenodo: [10.5281/zenodo.25340525](https://doi.org/10.5281/zenodo.25340525) and [10.5281/zenodo.25366174](https://doi.org/10.5281/zenodo.25366174).

The code and data are under the [MIT License](LICENSE).
