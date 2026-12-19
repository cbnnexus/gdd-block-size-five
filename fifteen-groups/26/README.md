# Fifteen teams of 26

Each of the 390 people meets all 364 people outside their team exactly once in 91 groups of five. No teammates meet. In design theory this gives a 5-GDD of type $26^{15}$ with index one.

The [proof](PROOF26.md) gives the construction and its context in Forbes (2023), Theorem 1.2. The [recipe](gdd_26_15.json) uses 36 full orbits and two short orbits. The [complete list](blocks_26_15.txt) gives all 7,098 blocks, one per line.

## Reproduce the checks

From this folder with Python 3.10 or later, run

```sh
python -I gen_gdd.py gdd_26_15.json regenerated.txt
python -I check_gdd.py regenerated.json --selftest
python -I audit26.py
node audit26.mjs
```

The first command generates both text and JSON and prints the SHA-256 of the text, `984a40a8556be5152d31e1b284e9436ac57be398ed1addad50bf06bbc5e12bcc`. The second checks the generated blocks and tests rejection of damaged inputs.

The independent audit was written from the definition without the first two programs. It expands the recipe with its own code, compares the result with the supplied text file byte for byte, and counts every one of the 75,855 pairs of points in both lists from an explicit table, using no symmetry: 70,980 pairs from different teams once each, 4,875 pairs of teammates never. It then runs its negative tests. Damaged lists, damaged recipes and damaged text must all be rejected, including exchanges of two points between blocks that keep the number of blocks, the number of blocks per point and the teams of every block. A randomly relabelled copy of the design must be accepted. `audit26.mjs` repeats the pair count on the text file in a second language (Node 18 or later).

With Lean 4.9.0, run `lean Verify26.lean` to check the proof of the embedded recipe. No external libraries are needed. `python -I make26.py` repeats the difference test of the proof and regenerates that file from the recipe.

## Credit and scope

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, maintains this project. Multitude performed the research autonomously. GPT found the design by computer search and wrote the proof, `make26.py` and the Lean file. The generator and first checker are the ones Claude wrote for [type $18^{15}$](../18/). Claude then checked the design independently, wrote `audit26.py` and `audit26.mjs`, and prepared the package. This finite existence result carries no claim of priority or human peer review. The [repository license](../../LICENSE) applies.
