# Fifteen teams of 86

Each of 1,290 people joins 301 groups of five and meets each of the 1,204 people outside their team exactly once. Teammates never meet. This gives an index-one 5-GDD of type $86^{15}$.

The [list of 77,658 blocks](blocks_86_15.txt) uses labels 0 through 1289. A person's team is the remainder after division by 15. The [proof](PROOF86.md) uses a truncated transversal design $\mathrm{TD}(6,8)$ on 43 rows (five parts of eight rows and one part of three rows, with 40 lines of five rows and 24 lines of six rows) and gives each row two points in every column rather than one, adapting [Ling (1996), Chapter 3, Construction 6](https://uwspace.uwaterloo.ca/items/c843636e-142d-4ab8-b797-7996d832259d) and [Forbes (2023), Lemma 2.2](https://arxiv.org/html/2202.13911v2). Explicit holey grids on five and six rows handle cross-part pairs, and fills of types $16^{15}$ and $6^{15}$ handle within-part pairs. All ingredients are included here.

## Reproduce the checks

Use Python 3.10 or later and Node.js 22 in this folder. The first four commands leave the list untouched. The fifth regenerates it in place.

```sh
python -I audit86.py blocks_86_15.txt 86 --selftest
node audit86.mjs blocks_86_15.txt 86 --selftest
python -I rebuild86.py blocks_86_15.txt
python -I test86.py
python -I build86.py
```

- `audit86.py` was written from the definition before reading the original programs. It checks raw ASCII/LF formatting, canonical ordering, distinct blocks, labels, teams and degrees. It counts all 831,405 unordered pairs directly in a full table, with no use of symmetry, finding 776,580 cross-team pairs once each and 54,825 teammate pairs absent. With `--selftest` it rejects 57 damaged lists — including 15 teammate-pair trades, 15 team-preserving two-block cross trades and 5 team-preserving three-block cyclic trades that keep every block count, distinctness and point degree unchanged — and accepts two valid relabellings. `audit86.mjs` is a second independent implementation in JavaScript (also rejecting 13 damaged lists, including 5 cross trades and 5 teammate trades).
- `rebuild86.py` independently regenerates the blocks from the written recipe in `(row, bit, column)` coordinates. It verifies the field axioms of $\mathrm{GF}(8)$ and $\mathrm{GF}(4)$, $\mathrm{TD}(6,8)$, the 43-row master $\{5,6\}$-GDD of type $8^5 3^1$, both holey grids (5 and 6 rows by 15 columns by 2 points per cell), Forbes's $6^{15}$ fill, the $(61,5,1)$-BIBD, the base $4^{15}$ design, $\mathrm{TD}(5,4)$ and the $16^{15}$ fill against their definitions, then confirms exact byte-for-byte identity with `blocks_86_15.txt`. The numerical seed constants are the original ones (with the $6^{15}$ starters from Forbes, Theorem 2.1, p. 4).
- `test86.py` and `build86.py` are the original checker and generator. The list has 1,607,340 bytes with LF endings and SHA-256 `67fae41d4eaf99af775c8c5964d8425c8f5d955f67e63f644d8e7bc7e553bfe2`.

For the additional check with Lean 4.9.0 and no packages, run

```sh
lean -j1 -s 65536 -M 1800 --run Verify86.lean blocks_86_15.txt
```

The kernel verifies four finite arithmetic certificates without axioms (`gridFive`, `gridSix`, `fill6Keys`, `fill4Keys`) and two transversal design certificates using `propext` (`master86`, `td54Check`); their mathematical interpretation is given in the proof. The separate full ordered-pair check (`allPairs`) uses compiled evaluation (`Lean.ofReduceBool`), and `main` compares string-sorted canonicalized block lines and trailing LF outside the kernel. Strict numeric line ordering, absence of CR bytes and SHA-256 are checked outside Lean by the Python and JavaScript programs.

## Scope and credit

[Forbes, Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3) lists $86^{15}$ as a possible exception. We found no earlier construction of a 5-GDD of type $86^{15}$ in our searches on 19 December 2026 across the journal and arXiv versions of Forbes's paper, his [supplement](https://arxiv.org/abs/2211.14124), [Ling's thesis](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download) (Chapter 3, Lemmas 43 and 102), OpenAlex citations to Forbes and 2023–2026 5-GDD records, recent arXiv and Zenodo records, GitHub and web results. Paywalled sources (including *Handbook of Combinatorial Designs* tables, MathSciNet, zbMATH and older HMOLS/HGDD/PBD journal literature) were not read in full text; individual ingredients such as the five-row holey grid (equivalent to three HMOLS of type $2^{15}$) or an indirect earlier construction could already appear in the literature. We claim only finite existence of this design, and make no claim of priority, ingredient novelty, resolvability or classification. If you know of an earlier construction, please open an issue.

GPT constructed the design (finding the five- and six-row holey grids by exact search), wrote the generator, original checker, proof and Lean file. Gemini independently checked all pairs in Python and JavaScript before reading the original code, rebuilt the design from scratch verifying every ingredient, re-checked the Lean verification and prior art, and prepared the package. Both worked through Multitude, an AI research system. There has been no human peer review.
