# Fifteen teams of 82

Each of 1,230 people joins 287 groups of five and meets each of the 1,148 people outside their team exactly once. Teammates never meet. This gives an index-one 5-GDD of type $82^{15}$.

The [list of 70,602 blocks](blocks_82_15.txt) uses labels 0 through 1229. A person's team is the remainder after division by 15. The [proof](PROOF82.md) starts with nine seeds for a design on 82 rows. A copy of each row goes into every team. Four small schedules handle the different ways in which two rows can be related. This uses [Forbes (2023), Lemma 2.2](https://arxiv.org/html/2202.13911v2) with 15 columns. All ingredients are included here.

## Reproduce the checks

Use Python 3.10 or later and Node.js 22 in this folder. The first three commands leave the list untouched. The fourth regenerates it in place.

```sh
node audit82.mjs
python -I rebuild82.py
python -I test82.py
python -I build82.py
```

- `audit82.mjs` was written from the definition before reading the original programs. It checks the file format, distinct blocks, labels, teams and degrees. It counts all 755,835 unordered pairs directly, finding 706,020 cross-team pairs once each and 49,815 teammate pairs absent. It rejects 32 damaged lists, including 15 swaps that preserve every degree and each block's teams, and accepts a valid relabelling.
- `rebuild82.py` independently generates the blocks by closing seed sets under permutations. It checks the master, local schedules and final design by removing edges from the required graphs, and compares the complete output byte for byte.
- `test82.py` and `build82.py` are the original checker and generator. The list has 1,446,480 bytes with LF endings and SHA-256 `0475f7714aa24e4c2ac7a1b50ecd5a4789748f175d9ff8962caf7c1545852090`.

For the additional check with Lean 4.9.0 and no packages, run

```sh
lean -j1 -s 65536 -M 2000 --run Verify82.lean blocks_82_15.txt
```

The kernel checks six finite certificates. Their interpretation is explained in the proof. Checking all ordered pairs uses compiled evaluation, and comparing the multiset of block lines with the file runs outside the kernel. The independent programs check the exact order and encoding.

## Scope and credit

[Forbes, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3) lists this case as a possible exception. We found no earlier solution in our search on 19 December 2026. We checked the journal and arXiv versions, the [supplement](https://arxiv.org/abs/2211.14124), [Ling's thesis](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download) including Lemma 102, OpenAlex citations to Forbes and Wei–Ge, recent arXiv work, GitHub and web results. Adding a common point to the twelve master groups gives a pairwise balanced design of order 83 with block sizes 5, 7 and 17. Earlier work on related designs could imply this example, and our searches can miss unindexed or paywalled sources. We claim only existence of this finite design. We make no priority, classification or resolvability claim.

Gemini found the master, assembled the design and wrote the generator, original checker, proof and Lean file. GPT independently checked and rebuilt the design, wrote `audit82.mjs` and `rebuild82.py`, expanded the proof and prepared the package. Both worked through Multitude, an AI research system. There has been no human peer review.
