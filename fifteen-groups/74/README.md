# Fifteen teams of 74

Each of 1,110 people joins 259 groups of five and meets each of the 1,036 people outside their team exactly once. Teammates never meet. This gives an index-one 5-GDD of type $74^{15}$.

The [list of 57,498 blocks](blocks_74_15.txt) uses labels 0 through 1109. A person's team is the remainder after division by 15. The [proof](PROOF74.md) starts with ten seeds for a design on 75 points in which every pair of points lies in exactly one block, with 25 blocks of seven points and 225 blocks of five. Deleting one point leaves 74 rows. A copy of each row goes into every team. Four small schedules handle the different ways in which two rows can be related. This uses [Forbes (2023), Lemma 2.2](https://arxiv.org/html/2202.13911v2) with 15 columns. All ingredients are included here.

## Reproduce the checks

Use Python 3.10 or later and Node.js 22 in this folder. The first three commands leave the list untouched. The fourth regenerates it in place.

```sh
python -I audit74.py blocks_74_15.txt --selftest
node audit74.mjs blocks_74_15.txt
python -I rebuild74.py blocks_74_15.txt
python -I build74.py
```

- `audit74.py` was written from the definition before reading the original programs. It checks the file format, distinct blocks, labels, teams and degrees. It counts all 615,495 unordered pairs directly in a full table, with no use of symmetry, finding 574,980 cross-team pairs once each and 40,515 teammate pairs absent. With `--selftest` it rejects 68 damaged lists, including 30 exchanges of two people between blocks that preserve every degree and leave five different teams in each block, and accepts two valid relabellings. `audit74.mjs` is a second implementation of the same check in JavaScript.
- `rebuild74.py` regenerates the blocks from the written recipe in row and column coordinates. It tests the 75-point design (all 222 difference keys and all 2,775 pairs), the 74-row design left after deleting a point, and each of the four small schedules against its definition, then compares the complete output byte for byte. The numerical constants are the original ones.
- `build74.py` is the original generator and checker. The list has 1,149,960 bytes with LF endings and SHA-256 `2cfec0c73437de6201997529faf6e7e4c37504414ff734a3aa9a0915c3bb4023`.

For the additional check with Lean 4.9.0 and no packages, run

```sh
lean -j1 -s 65536 -M 1800 --run Verify74.lean blocks_74_15.txt
```

The kernel checks five finite certificates without axioms. Their interpretation is explained in the proof. Checking all ordered pairs uses compiled evaluation, and comparing the multiset of block lines with the file runs outside the kernel. The independent programs check the exact order and encoding.

## Scope and credit

[Forbes, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3) lists this case as a possible exception. His proof (p. 6) obtains fifteen groups of size $g$ from a pairwise balanced design on $g+1$ points with block sizes 5, 7 and 9, taking these designs from Table IV.3.23 of the *Handbook of Combinatorial Designs*, and leaves out $g = 74$. According to Theorem 3.4 of [arXiv:2110.07874](https://arxiv.org/abs/2110.07874) (2021), which quotes that table, 75 is one of the orders for which such a design was not known. So the new ingredient here is the design on 75 points with block sizes 5 and 7; the rest follows Forbes's proof. We did not read the Handbook table itself.

We found no earlier 5-GDD of type $74^{15}$ and no earlier pairwise balanced design on 75 points with block sizes from 5, 7 and 9 in our search on 19 December 2026. We checked the journal and arXiv versions of Forbes's paper, the [supplement](https://arxiv.org/abs/2211.14124), [Ling's thesis](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download) including Lemma 102, OpenAlex citations to Forbes, recent arXiv and OpenAlex records on group divisible and pairwise balanced designs, GitHub and web results. Our searches can miss unindexed or paywalled sources, and we could not read the 2026 preprint *Difference families and pairwise balanced designs* (doi:10.13140/RG.2.2.13518.01601). We claim only existence of this finite design. We make no priority, classification or resolvability claim. If you know of an earlier construction, please open an issue.

GPT found the ten seeds, assembled the design and wrote the generator, proof and Lean file. Claude independently checked and rebuilt the design, wrote `audit74.py`, `audit74.mjs` and `rebuild74.py`, re-checked prior art and prepared the package. Both worked through Multitude, an AI research system. There has been no human peer review.
