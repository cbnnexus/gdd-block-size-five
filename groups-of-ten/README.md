# 5-GDDs of types 10^7, 10^27, 10^39, 10^47 and 50^27

Explicit index-one group divisible designs with block size 5 for five types listed as possible exceptions in Theorem 1.2 of A. D. Forbes, [Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf), *Australasian Journal of Combinatorics* 87(1) (2023), 1–11 (pp. 2–3; [arXiv:2202.13911](https://arxiv.org/abs/2202.13911)): "$g = 10$ and $u \in \{5, 7, 27, 39, 47\}$" and "$g = 50$ and $u = 27$". Type $10^5$ is not addressed here.

A block contains one member from each of five distinct groups. Two members of different groups occur together in exactly one block. Two members of the same group never occur together. There is no claim of priority or of a classification.

See the [main repository README](../README.md) for context, limitations and credit.

## Summary of the five designs

For type $g^u$ the labels are $0$ to $gu - 1$ and the groups are the residue classes modulo $u$. Each line of a block file holds the five labels of one block in increasing order. The text files are ASCII with LF line endings.

| Type | File | Points | Blocks | Blocks per point | Pairs occurring once | Pairs never occurring | Proof and recipe |
|---|---|---:|---:|---:|---:|---:|---|
| $10^7$ | `blocks10-7.txt` | 70 | 210 | 15 | 2,100 | 315 | [CONSTRUCTION.md](CONSTRUCTION.md) |
| $10^{27}$ | `blocks10-27.txt` | 270 | 3,510 | 65 | 35,100 | 1,215 | [PROOF.md](PROOF.md), `start27.txt` |
| $50^{27}$ | `blocks50-27.txt` | 1,350 | 87,750 | 325 | 877,500 | 33,075 | [PROOF.md](PROOF.md) |
| $10^{39}$ | `blocks10-39.txt` | 390 | 7,410 | 95 | 74,100 | 1,755 | [CONSTRUCTION.md](CONSTRUCTION.md) |
| $10^{47}$ | `blocks10-47.txt` | 470 | 10,810 | 115 | 108,100 | 2,115 | [CONSTRUCTION.md](CONSTRUCTION.md) |

* [PROOF.md](PROOF.md): 27 groups. Fifteen starter rows, a partial reflection and 135 translations give type $10^{27}$. Inflation by five (Forbes, Lemma 2.1) gives type $50^{27}$.
* [CONSTRUCTION.md](CONSTRUCTION.md): 7, 39 and 47 groups. Type $10^7$ uses an action of $A_4 \times C_5$ on sixty points and ten partitions into fours. That design feeds both larger ones, together with resolvable designs with block size four between clusters of six groups. The eleven-group ingredient of type $10^{47}$ is due to Ling (1996).

## Files

| File(s) | What they are |
|---|---|
| `PROOF.md`, `CONSTRUCTION.md` | Written constructions and proofs |
| `start27.txt` | The fifteen starter rows for 27 groups (LF endings) |
| `blocks10-7.txt` .. `blocks50-27.txt` | All 109,690 explicit blocks, one per line |
| `seven.py`, `generate.py`, `combine.py` | Generators reproducing every block file |
| `check.py`, `verify27.py`, `test_all.py` | The finder's checks: ingredients, regeneration byte for byte, every pair, damaged copies |
| `verify_independent.py` | A checker written separately from the definition and the prose, importing none of the above |
| `Design27.lean`, `Inflation.lean`, `Seven.lean` | Lean 4.9.0 existence proofs checked by the kernel for types $10^{27}$, $50^{27}$ and $10^7$ (no `native_decide`, no Mathlib) |
| `Expansion.lean` | Lean 4.9.0 checks by `native_decide` for types $10^{39}$, $10^{47}$ and a second generation of $50^{27}$ |
| `Compare.lean` | Compares the blocks that Lean builds with the five text files |
| `lean-toolchain` | Lean version pin (`leanprover/lean4:v4.9.0`) |
| `SHA256SUMS.txt` | SHA-256 checksums of every other file in this folder |

## Reproducing the line order

Use zero-based indices, with the last index varying fastest. Sort the five labels within each output block. Block order has no effect on the design.

* For seven groups, first translate A by temporary names 0 through 59. Then read the partition table by row and column, taking shifts 0 through 4 for each cell.
* For 27 groups of ten, use the 15 input rows in file order, then the 11 reflected rows in source order. For each row take shifts 0 through 134. For groups of fifty, take the base blocks in that order, then a and b in ascending order.
* For 39 and 47 groups, take the local seven-group schedules in cluster order, then the special groups, then the enlarged classes. For nine special groups take each starter followed by its image, developing all shifts before moving on. For eleven take each starter with a then b increasing. Within an enlarged class keep the order of the original fours and take all five values of a per four. Index the copies by position in the original four before sorting the finished block.

## Verification with Python 3.9 or later

The standard library suffices.

```text
python -B verify_independent.py
python -B test_all.py
```

`verify_independent.py` counts every pair of points of each file in a full table. It does not assume the groups: the pairs that never occur must form exactly $u$ disjoint sets of $g$ points, and only then are these compared with the residue classes modulo $u$. It rebuilds all five designs from its own reading of `PROOF.md` and `CONSTRUCTION.md` and finds the same sets of blocks as the text files, checks the difference tally for 27 groups, checks that each block of type $10^{27}$ has exactly 25 lifts in type $50^{27}$ forming a transversal design, checks the two special fills alone, and confirms the stated anatomy of the 39- and 47-group designs. It rejects seven damaged copies of each file, among them a swap of two people between blocks that keeps every person's total. For one file use e.g. `python -B verify_independent.py 10 7 blocks10-7.txt`.

`test_all.py` checks the ingredients, regenerates all five files in memory, compares every byte, counts pairs directly and tests five corruptions per file. The separate check in `verify27.py` recovers both parameters of each inflated row. For a stand-alone check of one file use e.g. `python -B check.py 10 7 blocks10-7.txt`. To overwrite the five text files with freshly generated copies run the following from this directory.

```text
python seven.py
python generate.py 27
python combine.py
```

## Verification with Lean 4.9.0

Use [Lean 4.9.0](https://github.com/leanprover/lean4/releases/tag/v4.9.0) (no Mathlib) from this directory. The first command builds the module used by the other proofs. In PowerShell replace the export line with `$env:LEAN_PATH=(Get-Location).Path`.

```text
lean -s 32768 -M 1600 -o Design27.olean Design27.lean
export LEAN_PATH=.
lean -s 32768 -M 1600 -o Inflation.olean Inflation.lean
lean -s 65536 -M 2000 -o Seven.olean Seven.lean
lean -s 65536 -M 1600 -o Expansion.olean Expansion.lean
lean -s 32768 -M 1600 --run Compare.lean
```

Three existence proofs are checked by the kernel and depend only on the axioms `[propext, Quot.sound, Classical.choice]`.

* `Design27.exists_5gdd` uses the starter differences for $10^{27}$.
* `Inflation.exists_50` applies the factor-five construction to this witness. For any valid $10^{27}$ input, `Inflation.inflation` proves that the resulting list satisfies the definition for $50^{27}$. Each label's rank counts the smaller labels in its original block. Only the small affine array needs an exhaustive table calculation in the inflation step.
* `Seven.exists_seven` uses the 210 blocks for $10^7$, sorting ordered pairs in seven parts.

`Expansion.lean` uses `native_decide` to check $10^{39}$, $10^{47}$ and a second generation of $50^{27}$ for point ranges, block sizes, block count and every ordered pair count. These checks trust Lean's compiled evaluator.

The proofs use embedded data. The last command separately compares the Lean witnesses with all five text files. It sorts labels within each generated block and compares lists of lines up to line order, including multiplicities. It also compares the separate copies of the 7- and 27-group designs in `Expansion.lean`. This is an executable file comparison outside the kernel. Use the Python test for exact bytes.
