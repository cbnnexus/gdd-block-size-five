# 5-GDD of type 2^95

A group divisible design with block size 5 and index 1 on 190 points in 95 groups of two, with 1,786 blocks. See the [main page](../README.md) for the statement, the context and the limitations.

| File | What it is |
|---|---|
| `blocks95.txt` | all 1,786 blocks, one per line |
| `PROOF95.md` | the recipe and its proof by differences |
| `generate95.py`, `verify95.py`, `test95.py` | rebuild the blocks, check every pair, test the proof's tables and the checker |
| `Design95.lean` | Lean 4.9.0 statements and proofs |
| `check_gdd.py` | separate checker written from the definition |
| `rebuild_check.py` | separate rebuild of the design from the prose of `PROOF95.md` |
| `proofcheck.py` | separate check of each statement made in the proof |
| `SHA256SUMS.txt` | SHA-256 of each file above |

Points are 0 to 189. The groups are the pairs {i, i+95} for i from 0 to 94. The construction sets aside 42 special points that carry a 5-GDD of type 2^21 of their own.
