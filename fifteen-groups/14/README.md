# Fifteen groups of 14

Each of 210 people joins 49 groups of five and meets each of the 196 people outside their team exactly once. Teammates never meet. This gives an index-one 5-GDD of type $14^{15}$.

The [list of 2,058 blocks](blocks_14_15.txt) uses labels 0 through 209 in numeric lexicographic order. A person's team is the remainder after division by 15. The [construction and proof](PROOF14.md) act with $A_5 \times \mathbb{Z}_7$ on $(A_5 / H) \times \mathbb{Z}_7$, where $H = \langle (0\,1)(2\,3) \rangle$ sits inside the Klein four-group $V = \langle (0\,1)(2\,3), (0\,2)(1\,3) \rangle$ so the 15 groups correspond to the cosets $pV$. Eight starter blocks yield disjoint orbits of sizes 42, 42, 84, 210, 420, 420, 420, and 420.

## Reproduce the checks

Run from this folder with Python 3.10 or later, Node.js 22, and any C++17 compiler. The first five commands leave `blocks_14_15.txt` untouched; the last regenerates it in place.

```sh
python -I audit14.py blocks_14_15.txt 14 --self-test
node audit14.mjs blocks_14_15.txt 14 --self-test
python -I rebuild14.py
node test14.mjs
python -I build14.py
```

And with a C++17 compiler (for example `c++ -O2 -std=c++17 audit14.cpp -o audit14` or MSVC `cl /O2 /std:c++17 /EHsc audit14.cpp`):

```sh
./audit14 blocks_14_15.txt 14 --self-test
```

- `audit14.cpp`, `audit14.py`, and `audit14.mjs` are three independent exact checkers written from the mathematical definition before reading the original programs. Each parses `blocks_14_15.txt` strictly (ASCII, LF endings, no CR bytes, canonical spacing and strictly increasing numeric order), verifies block distinctness, team distinctness, uniform degree 49, and counts all 21,945 unordered pairs directly in a flat table with no use of symmetry: all 20,580 cross-team pairs occur once and all 1,365 within-team pairs occur zero times. Their `--self-test` suites together reject 132 malformed, incomplete, duplicate, and count-/degree-preserving corruptions (including 40 team- and degree-preserving cross-pair trades and 40 teammate-creating degree-preserving trades) and accept 13 random group-preserving relabellings.
- `rebuild14.py` independently reconstructs the entire construction from scratch from the mathematical description in `PROOF14.md`, checking $|A_5|=60$, the subgroups $H$ and $V$, all 30 canonical coset representatives $R_0,\ldots,R_{29}$, invariance of the 15 groups $pV$, the transitivity proof through internal point 0 (counts 1, 1, 2, 5, 10, 10, 10, 10 summing to 49 blocks and covering all 196 non-teammate partners once), the full 420-element orbit expansion, the file-label bijection, all 21,945 pairs, and exact byte-for-byte agreement with `blocks_14_15.txt`.
- `build14.py` and `test14.mjs` are the original deterministic generator and generator-closure verifier. The block list has 35,770 bytes with LF endings and SHA-256 `b1079cd272908001fc0cb8803abc02767eda52e800b79c1415cc9965b25bf09c`.

With Lean 4.9.0 and no extra packages, run

```sh
lean -j1 -s 65536 -M 1800 --run Verify14.lean blocks_14_15.txt
```

The Lean 4.9.0 kernel verifies `Design14.representatives` and `Design14.localCheck` without axioms; their interpretation as a complete design uses the transitivity argument in `PROOF14.md`. Separately, `Design14.allPairs` checks all 2,058 blocks and all $210 \times 210$ ordered pairs via compiled evaluation (`Lean.ofReduceBool`), and `main` compares raw bytes against `blocks_14_15.txt` outside the kernel.

## Scope and credit

[Forbes, Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3) lists $14^{15}$ as a possible exception. We found no earlier construction of a 5-GDD of type $14^{15}$ in searches on 19–20 December 2026 across the journal and arXiv (`2202.13911v2`) versions of Forbes's paper, his [supplement](https://arxiv.org/abs/2211.14124) (`2211.14124v3`), [Ling's thesis](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download) (Chapter 3, Lemma 43), OpenAlex citations to Forbes and Forbes's author record through 2026, recent arXiv records, GitHub, and web results. Paywalled sources (such as MathSciNet, zbMATH, and older proceedings), unindexed theses, and indirect constructions could conceal an earlier result. We claim only finite existence of this design, and make no claim of priority, resolvability, or classification. If you know of an earlier construction, please open an issue.

GPT found the $A_5 \times \mathbb{Z}_7$ exact-cover solution and wrote the generator, proof, original Node check, and Lean file. Gemini independently checked all pairs in C++17, Python, and JavaScript before reading the original code, rebuilt the design from scratch from the written proof, re-ran Lean, re-checked live sources and prior art, and prepared the package. Both worked through Multitude, an AI research system. There has been no human peer review.
