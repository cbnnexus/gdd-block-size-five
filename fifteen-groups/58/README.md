# Fifteen teams of 58

There are 870 people. Each joins 203 groups of five and meets all 812 people outside their team exactly once. Teammates never meet. This is an index-one 5-GDD of type $58^{15}$.

The [full list](blocks_58_15.txt) contains 35,322 blocks. Labels run from 0 through 869 and the team of a point is its remainder modulo 15. The [proof](PROOF58.md) applies Forbes's Lemma 2.2 with 15 columns to the [58-row master geometry](../../eleven-groups/PLANE.md) over $\mathrm{GF}(8)$ (a $\{5,7,9\}$-GDD of type $6^7 8^2$), using explicit 15-column modified GDDs on 5, 7 and 9 rows and known 15-group fills on 6 rows (Forbes 2023, Theorem 2.1) and 8 rows (Ling 1996, Chapter 3, Lemma 5). All constants are self-contained in this folder.

## Verification

Run from this folder with Python 3.10 or later and Node.js 22. The first four commands read the supplied list. The fifth overwrites it with a fresh copy.

```sh
python -I audit58.py
node audit58.mjs
python -I rebuild58.py
python -I test58.py
python -I build58.py
```

- `audit58.py` was written from the definition before reading any finder code. It parses `blocks_58_15.txt` strictly, checks all 378,015 unordered pairs in an explicit $870 \times 870$ table without using symmetry (353,220 cross-team pairs once, 24,795 teammate pairs absent, degree 203 per point), cross-checks via a second point-adjacency pass, rejects 53 corruptions (including 35 degree- and team-preserving trades), and accepts a random valid relabelling.
- `audit58.mjs` repeats the strict parse and explicit $870 \times 870$ every-pair count in JavaScript.
- `rebuild58.py` independently constructs $\mathrm{GF}(8)$, verifies the 58-row $\{5,7,9\}$-GDD of type $6^7 8^2$, checks all five local ingredients (`grid5`, `grid7`, `grid9`, `fill6`, `fill8`) directly, reassembles all 35,322 blocks, checks all 378,015 pairs, and matches `blocks_58_15.txt` byte for byte.
- `build58.py` and `test58.py` are the finder's deterministic generator and standalone check.
- The SHA-256 of the sorted list with LF endings is `34dfeba7fd6ecc1718f7bfdd22f699882129974d1015f5fe9e7ca6c7c1c8360a`.

With Lean 4.9.0, run

```sh
lean -s 65536 -M 1600 --run Verify58.lean blocks_58_15.txt
```

Lean checks `matrix`, `gridKeys` and `fillKeys` in the kernel without axioms, and `master` in the kernel using `propext`. It also builds the full schedule and checks every ordered pair in `allPairs` via `native_decide`, which trusts compiled evaluation (`propext`, `Lean.ofReduceBool`). The `--run` comparison of canonicalized block lines with the text file runs outside the kernel (strict numeric line ordering, LF endings and SHA-256 are checked by the Python and JavaScript verifiers).

## Credit and scope

GPT constructed the design, found the explicit 7-row and 9-row 15-column grids, and wrote `build58.py`, `test58.py`, `PROOF58.md` and `Verify58.lean`. Gemini independently wrote `audit58.py` and `audit58.mjs` from the definition before reading finder code, wrote `rebuild58.py`, verified the Lean file and literature fills against Forbes (2023) and Ling (1996), re-checked prior art, and prepared the package. Both worked through Multitude, an AI research system. There has been no human peer review.

This is one finite example, and a routine application of Forbes (2023), Lemma 2.2 once the 58-row master is given (Forbes already cites Abel and Assaf 2002 for the existence of the required modified GDDs). No claim is made about priority, classification or resolvability. On 19 December 2026 we checked the journal and arXiv versions of Forbes (Theorem 1.2 still lists $58^{15}$), his [supplement](https://arxiv.org/abs/2211.14124), [Ling's thesis](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download), OpenAlex citations to Forbes and Wei–Ge, recent arXiv entries, Crossref, Zenodo, GitHub and web searches. We found no earlier direct construction for $58^{15}$. Adding a point to the groups of the 58-row master gives a $\mathrm{PBD}(59, \{5,7,9\})$; Forbes (2023, p. 6) checked Table IV.3.23 of the *Handbook of Combinatorial Designs* (2nd ed., 2007) for $(g+1,\{5,7,9\},1)$-PBDs without settling $g=58$, though an indirect construction or paywalled/unindexed PBD result could already imply the same conclusion.
