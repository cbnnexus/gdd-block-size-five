# Fifteen groups of 22

The [construction and proof](PROOF22.md) give an index-one 5-GDD with fifteen groups of size 22. Two layers of a group of order 165 give four short orbits and thirty full orbits.

The [block list](blocks_22_15.txt) has 5,082 rows in numeric lexicographic order, each containing five increasing labels from 0 through 329. Team membership is the remainder modulo 15. Each person appears 77 times. All 50,820 pairs from different teams meet once each and all 3,465 teammate pairs are absent.

## Reproduction

Run from this folder with Python 3.11 or newer. The last command writes a separate copy.

~~~sh
python -I audit_pairs.py 22 blocks_22_15.txt
python -I rebuild22.py
python -I test22.py
python -I build22.py copy.txt
~~~

The independent audit counts every pair directly, checks degrees, teams and strict formatting, rejects 25 corruptions including ten degree-preserving swaps, and accepts a valid relabelling. The independent rebuild reads the numerical rows in the proof, starts the short orbits from the conjugate subgroups and closes each seed under generating permutations. It checks every byte against the list (93,170 bytes, ASCII with LF endings).

SHA-256 is 67532244bc1a0c0018a83dabcefaf35649f7406dbe93f73d7e107e04548c2f5a.

With Lean 4.9.0 and no extra packages, run

~~~sh
lean -j1 -s 65536 -M 1800 --run Verify22.lean blocks_22_15.txt
~~~

The kernel checks the arithmetic certificates in the proof. Their interpretation requires the written argument. The full ordered-pair test uses compiled evaluation (Lean.ofReduceBool). File comparison runs outside the kernel and allows reordered lines. Python checks strict order.

## Scope and credit

[Forbes, Theorem 1.2, pp. 2-3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3) lists this type as a possible exception. We found no earlier solution in searches of Forbes and his [supplement](https://arxiv.org/abs/2211.14124), [Ling's thesis](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download) (Chapter 3, Lemmas 43 and 102), OpenAlex citations, recent arXiv records, GitHub and the web in December 2026. Ling gives the eleven-group case in Lemma 14. Earlier indirect constructions, paywalled papers and unindexed work may have been missed. We claim only this finite existence result and make no priority claim.

Gemini found the construction and supplied the generator, original tests, proof draft and Lean checks. GPT wrote the independent audit and rebuild, corrected the coset argument, checked the sources and reran the tests. Both worked through Multitude, an AI research system. There has been no human peer review.
