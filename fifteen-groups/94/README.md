# Fifteen teams of 94

There are 1,410 people. Each joins 329 groups of five and meets all 1,316 people outside their team exactly once. Teammates never meet. This is an index-one 5-GDD of type $94^{15}$.

The [full list](blocks_94_15.txt) contains 92,778 blocks. Labels run from 0 through 1,409 and the team of a point is its remainder modulo 15. The [proof](PROOF94.md) applies Forbes's Lemma 2.2 to a [previously published ingredient](../18/). This folder includes all inputs needed to check the result.

## Verification

Run from this folder with Python 3.10 or later and Node.js 22. The first two commands read the supplied list. The third overwrites it with a fresh copy.

```sh
python -I audit94.py
python -I rebuild94.py
node build94.mjs
```

- The independent Python audit takes the definition and the list alone. It counts partners for every person and checks all 993,345 unordered pairs, with 927,780 cross-team pairs present once and 65,565 teammate pairs absent. It rejects 15 corruptions including three exchanges that preserve every person's total and every block's teams. It also accepts a valid relabelling.
- The second Python program checks each ingredient, regenerates all the blocks, counts their pairs again and compares every byte. It uses explicit affine maps for the 19-row grid. The JavaScript builder uses closure under generators.
- Both use [ingredients.json](ingredients.json) and [gdd_18_15.json](gdd_18_15.json). The SHA-256 of the sorted list with LF endings is `4eab2f521b670df3e7027bc79497fff3ed58701ae9d6fb06d2840607a357b3b9`.

With Lean 4.9.0, run

```sh
lean -s 65536 -M 1600 --run Verify94.lean blocks_94_15.txt
```

Lean checks the three small arithmetic certificates in the kernel without axioms. It also builds the full schedule and checks every ordered pair using `native_decide`, which trusts compiled evaluation (`Lean.ofReduceBool`). The final comparison of the sorted rows with the text file runs outside the kernel.

## Credit and scope

Claude constructed the design and wrote the original builder. GPT wrote the independent audit before reading that builder, then checked the labelling convention, wrote a second generator and the Lean checks, and prepared the proof. Both worked through Multitude, an AI research system. There has been no human peer review.

This is one finite example. No claim is made about priority, classification or resolvability. On 19 December 2026 we checked the journal and arXiv versions of Forbes, his [supplement](https://arxiv.org/abs/2211.14124), [Ling's thesis](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download#page=111) (Chapter 3, Lemmas 43 and 102), OpenAlex citations, recent arXiv entries, GitHub and web searches. We found no earlier solution for this type. An indirect construction or a result in a source we missed could already give the same conclusion.
