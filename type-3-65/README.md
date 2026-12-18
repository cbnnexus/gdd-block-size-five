# 5-GDD of type 3^65

A group divisible design with block size 5 and index 1 on 195 points in 65 groups of three, with 1,872 blocks. See the [main page](../README.md) for the statement, the context and the limitations.

| File | What it is |
|---|---|
| `recipe.txt` | the 13 starter blocks |
| `blocks.txt` | all 1,872 blocks, one per line |
| `PROOF.md` | the construction and its proof by differences |
| `generate.py`, `check.py`, `test.py` | rebuild the blocks, check every pair, test the checker |
| `Design.lean` | Lean 4.8.0 statement and proofs |
| `verify_independent.py` | separate checker written from the definition |
| `IndependentCheck.lean` | separate Lean 4.8.0 check |
| `SHA256SUMS.txt` | SHA-256 of each file above |

Points are 0 to 194. The groups are the sets {i, i+32, i+64} and {96+i, 128+i, 160+i} for i from 0 to 31, and {192, 193, 194}.
