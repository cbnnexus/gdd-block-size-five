# 5-GDD of type 2^115

A group divisible design with block size 5 and index 1 on 230 points in 115 groups of two, with 2,622 blocks. See the [main page](../README.md) for the statement, the context and the limitations.

| File | What it is |
|---|---|
| `blocks115.txt` | all 2,622 blocks, one per line |
| `PROOF115.md` | the recipe and its proof by differences |
| `generate115.py`, `verify115.py`, `test115.py` | rebuild the blocks, check every pair, test the proof's tables and the checker |
| `Design115.lean` | Lean 4.9.0 statements and proofs |
| `check_gdd.py` | separate checker written from the definition |
| `rebuild_check.py` | separate rebuild of the design from the prose of `PROOF115.md` |
| `proofcheck.py` | separate check of each statement made in the proof |
| `SHA256SUMS.txt` | SHA-256 of each file above |

Points are 0 to 229. The groups are the pairs {i, i+115} for i from 0 to 114. The construction sets aside 50 special points that carry a 5-GDD of type 2^25 of their own.
