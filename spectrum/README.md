# When can six or more equal teams meet in groups of five?

Christopher Nelson · Multitude Observatory - Multipass AI LLC · [ORCID](https://orcid.org/0009-0008-1359-2574)

**Theorem (computer-assisted).** Let $g,u$ be integers with $g\ge 1$ and $u\ge 6$. An index-one group divisible design of type $g^u$ with block size five exists if and only if

$$
4\mid g(u-1),\qquad 20\mid g^2u(u-1),\qquad (g,u)\notin\{(2,11),(2,15)\}.
$$

There are $u$ teams of $g$ people each. A block is a set of five people. Teammates never meet, and every pair from different teams meets exactly once. There is no requirement to arrange meetings in parallel rounds. The theorem says nothing about uniqueness or about five teams, including $10^5$.

## Proof

**Counting.** Each occurrence of a person accounts for four of that person's $g(u-1)$ partners. Each block accounts for ten of the $g^2\binom{u}{2}$ pairs. Thus the degree of every point is $g(u-1)/4$ and the number of blocks is $g^2u(u-1)/20$. Both must be integers.

**Eleven pairs.** This is a known exclusion in [Forbes, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=2). Here is a direct check. The point-by-block incidence matrix $N$ would be square of order 22 with row sums five. With $M$ swapping teammates and $J$ all ones,

$$ NN^\mathsf{T}=4I+J-M. $$

Over the reals its eigenvalues are 5 on the eleven independent within-team differences, 3 on the ten-dimensional space of team-constant vectors of sum zero, and 25 on the constant line. The determinant $5^{11}3^{10}25$ has odd 5-adic valuation, impossible for $(\det N)^2$ with integral $N$.

**Fifteen pairs.** Here a design would be a packing of 42 five-sets on 30 points with no repeated pair. Conversely, any such packing has point degrees at most seven as $4r\le29$. Since $42\cdot5=30\cdot7$, every degree is seven. Each point misses exactly one other point, so the missing pairs form 15 disjoint teams. This proves the equivalence with no symmetry assumption.

We use the [computer-assisted exclusion of that packing](https://github.com/cbnnexus/gdd-block-size-five/tree/6affd10dad834739868ca17fa30d08715e0c51a8/type-2-15). Its incidence argument forces a nonconstant coloring of the teams modulo five. The reduction gives 29 possible tables of block shapes together with restrictions on the shapes through each point. The exhaustive searches rule out every table. [Verification details](VERIFY.md) give the separate proof obligations, results of both replays and the link from this design definition to the reduction. Only the upper bound is needed.

**Sufficiency.** Assume the conditions in the theorem. We invoke A. D. Forbes, [*Group divisible designs with block size five*](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=2), Australas. J. Combin. **87** (2023), 1–11, equation (1) and Theorem 1.2, pp. 2–3 ([arXiv v2](https://arxiv.org/html/2202.13911v2#S1.Thmtheorem2)). It gives existence outside the fixed exclusions and the possible exceptions. The fixed exclusions have either $u=5$ or $(g,u)=(2,11)$. Expand each line of the possible exceptions as a Cartesian product, with group size first.

| $g$ | $u$ | Number | Disposition |
|---|---|---:|---|
| 3 | 65 | 1 | witness |
| 2 | 15, 75, 95, 115 | 4 | 15 excluded above, three witnesses |
| 6 | 35, 95 | 2 | witnesses |
| 14, 18, 22, 26, 38, 58 | 11, 15 | 12 | witnesses |
| 74, 82, 86, 94 | 15 | 4 | witnesses |
| 10 | 5, 7, 27, 39, 47 | 5 | 5 outside scope, four witnesses |
| 50 | 27 | 1 | witness |

These disjoint products have 29 entries. Exactly 28 lie in scope. Removing the already excluded $(2,15)$ leaves the 27 keys in the [witness manifest](manifest.tsv). For each, [verify.py](verify.py) reads every block, checks degrees, reconstructs the teams from nonmeeting pairs and checks the required multiplicity of **every** pair. All 27 pass. These explicit finite designs cover every remaining case. $\square$

## Evidence and scope

Each nonnumeric directory in the manifest is relative to [this exact Git tree](https://github.com/cbnnexus/gdd-block-size-five/tree/6affd10dad834739868ca17fa30d08715e0c51a8). The other paths start with a Zenodo record number.

| Types | Source |
|---|---|
| $3^{65},2^{95},2^{115}$ | [Individual directories](https://github.com/cbnnexus/gdd-block-size-five/tree/6affd10dad834739868ca17fa30d08715e0c51a8) |
| Six types with $u=11$ | [Eleven groups](https://github.com/cbnnexus/gdd-block-size-five/tree/6affd10dad834739868ca17fa30d08715e0c51a8/eleven-groups) |
| Ten positive types with $u=15$ | [Fifteen groups](https://github.com/cbnnexus/gdd-block-size-five/tree/6affd10dad834739868ca17fa30d08715e0c51a8/fifteen-groups) |
| Four types with $g=10$ and $50^{27}$ | [Groups of ten and fifty](https://github.com/cbnnexus/gdd-block-size-five/tree/6affd10dad834739868ca17fa30d08715e0c51a8/groups-of-ten) |
| $2^{75}$ | [25340525](https://doi.org/10.5281/zenodo.25340525) |
| $6^{35}$ | [25356025](https://doi.org/10.5281/zenodo.25356025) |
| $6^{95}$ | [25366174](https://doi.org/10.5281/zenodo.25366174), `blocks.txt` **inside** `gdd-6-95.zip`. The loose file repeats the 35-team design. |

The contribution here is the combined statement and verification. The finite ingredients come from earlier work. In particular, Chi Hung Alan Ling already constructed $22^{11}$ in [*Pairwise Balanced Designs and Related Codes*](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content#page=115), Waterloo PhD thesis (1996), Chapter 3, Lemma 88, pp. 101–102. The manifest uses an alternate design.

GPT prepared this synthesis and its original checks (`verify.py`, `sources.py`, `audit.py`, `Spectrum.lean`, `Bridge.lean`) for Multitude. Gemini independently checked the theorem from the definition (`check_independent.py`), re-parsed both live versions of Forbes (2023), verified the $2^{11}$ determinant via exact integer arithmetic, re-checked all 27 witnesses and 274 negative controls, audited all eight Lean files and both $2^{15}$ C++ implementations, and replayed Lean 4.9.0 and both $2^{15}$ exhaustive searches from scratch. The earlier packages describe their own contributors. The proof depends on the published spectrum theorem and external computations, including the C++ searches. We make no claim of priority, human peer review or end-to-end formal verification.
