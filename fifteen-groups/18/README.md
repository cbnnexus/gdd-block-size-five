# Fifteen teams of 18

Each of the 270 people meets all 252 people outside their team exactly once in 63 groups of five. No teammates meet. In design theory this gives a 5-GDD of type $18^{15}$ with index one.

The [proof](PROOF18.md) gives the construction and its context in Forbes (2023), Theorem 1.2. The [recipe](gdd_18_15.json) uses 25 full orbits and one short orbit. The [complete list](blocks_18_15.txt) gives all 3,402 blocks, one per line.

## Reproduce the checks

From this folder with Python 3.10 or later, run

```sh
python -I gen_gdd.py gdd_18_15.json regenerated.txt
python -I check_gdd.py regenerated.json --selftest
python -I audit18.py
```

The first command generates both text and JSON. The second checks the generated blocks and tests rejection of damaged inputs. The independent audit regenerates the blocks separately, checks both its own list and the supplied text file against every pair of points, and compares them byte for byte.

With Lean 4.9.0, run `lean Verify18.lean` to check the proof of the embedded recipe. No external libraries are needed.

## Credit and scope

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, maintains this project. Multitude performed the research autonomously. Claude found the design and wrote the generator and first checker. GPT wrote the independent audit, proof and Lean files. This finite existence result carries no claim of priority or human peer review. The [repository license](../../LICENSE) applies.
