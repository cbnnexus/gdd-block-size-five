# 5-GDDs with eleven groups: types 14^11, 18^11, 22^11, 26^11, 38^11 and 58^11

Explicit index-one group divisible designs with block size 5 and 11 equal groups of size $g$ for all six values $g \in \{14, 18, 22, 26, 38, 58\}$ listed as possible exceptions at $u = 11$ in Theorem 1.2 of A. D. Forbes, [Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf), *Australasian Journal of Combinatorics* 87(1) (2023), 1–11 (pp. 2–3; [arXiv:2202.13911](https://arxiv.org/abs/2202.13911)).

Type $22^{11}$ was already constructed directly in Chi Hung Alan Ling, [Pairwise Balanced Designs and Related Codes](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content#page=115), University of Waterloo PhD thesis (1996), Chapter 3, Lemma 88, pp. 101–102. Both Ling's 1996 design (`ling.py`) and an alternate reflected-product design (`22.txt`, `blocks22.txt`) are included and verified here, with no new existence claim for $22^{11}$. The five newly constructed cases are $14^{11}$, $18^{11}$, $26^{11}$, $38^{11}$, and $58^{11}$.

Conditional on Forbes (2023), Theorem 1.2 (which incorporates the known nonexistence of $2^{11}$ and establishes all other even $g \ge 4$), these six finite constructions imply that for positive integer $g$, an index-one 5-GDD of type $g^{11}$ exists if and only if $g$ is even and $g \ge 4$.

See the [main repository README](../README.md) for context, limitations, and credit, and [ELEVEN.md](ELEVEN.md) for the full portable construction guide.

## Summary of the six designs

Points are labeled $0, 1, \dots, 11g - 1$; the 11 groups are always the residue classes modulo 11.

| Type | Points | Blocks | Replication | Eligible pairs | Teammate pairs | Status | Proof & recipe |
|---:|---:|---:|---:|---:|---:|---|---|
| $14^{11}$ | 154 | 1,078 | 35 | 10,780 | 1,001 | Newly constructed | [PROOF.md](PROOF.md), `14.txt` |
| $18^{11}$ | 198 | 1,782 | 45 | 17,820 | 1,683 | Newly constructed | [PROOF.md](PROOF.md), `18.txt` |
| $22^{11}$ | 242 | 2,662 | 55 | 26,620 | 2,541 | Known (Ling 1996, Lemma 88) | [LING.md](LING.md), `ling.py`, `22.txt` |
| $26^{11}$ | 286 | 3,718 | 65 | 37,180 | 3,575 | Newly constructed | [REFLECTED.md](REFLECTED.md), `26.txt` |
| $38^{11}$ | 418 | 7,942 | 95 | 79,420 | 7,733 | Newly constructed | [BINARY.md](BINARY.md), `38.txt` |
| $58^{11}$ | 638 | 18,502 | 145 | 185,020 | 18,183 | Newly constructed | [PLANE.md](PLANE.md), `plane.py` |

## Files

| File(s) | What they are |
|---|---|
| `ELEVEN.md` | Combined guide, counts, and conditional corollary |
| `PROOF.md`, `LING.md`, `REFLECTED.md`, `BINARY.md`, `PLANE.md` | Written constructions, difference certificates, and sources |
| `14.txt`, `18.txt`, `22.txt`, `26.txt`, `38.txt` | Compact starter seed files (LF endings) |
| `blocks14.txt` .. `blocks58.txt` | All 35,684 explicit blocks, sorted ascending, one per line (LF) |
| `generate.py`, `twisted.py`, `binary.py`, `plane.py`, `ling.py` | Generators reproducing every block file (and Ling's $22^{11}$) |
| `check.py`, `test.py`, `test58.py`, `verify_all.py` | Finder's exhaustive verifiers, SHA-256 checks, and 188 negative controls |
| `gemini_verify.py` | Independent checker built from definitions/prose for 14, 18, both 22 designs, and 58 (112 negative controls) |
| `gemini_verify_26_38.py` | Independent checker built from definitions/prose for 26 and 38 (114 negative controls, prose & Lean constant cross-checks) |
| `GeminiVerify.lean` | Independent pure-kernel Lean 4.9.0 proofs of `exists_5gdd_14`, `exists_5gdd_18`, `exists_5gdd_58` (no `native_decide`, no `sorry`) |
| `GeminiVerify26_38.lean` | Independent pure-kernel Lean 4.9.0 proofs of `exists_5gdd_26`, `exists_5gdd_38` (no `native_decide`, no `sorry`) |
| `Complete.lean` | Finder's pure-kernel Lean 4.9.0 proofs importing `GeminiVerify` for Ling's 22, 26, and 38 (no `native_decide`, no `sorry`) |
| `Design.lean`, `Plane58.lean` | Earlier optional finder Lean files (`native_decide`) referenced in `PROOF.md` and `PLANE.md` |
| `lean-toolchain` | Lean version pin (`leanprover/lean4:v4.9.0`) |
| `SHA256SUMS.txt` | SHA-256 checksums of every file in this folder |

## Quick verification

With Python 3.10 or later (standard library only):

```text
python -B gemini_verify.py
python -B gemini_verify_26_38.py
python -B verify_all.py
python -B ling.py
```

With [Lean 4.9.0](https://github.com/leanprover/lean4/releases/tag/v4.9.0) (no Mathlib):

```text
lean -o GeminiVerify.olean GeminiVerify.lean
lean GeminiVerify26_38.lean
LEAN_PATH=. lean -s 32768 -M 1800 Complete.lean
```

In PowerShell, set `$env:LEAN_PATH = (Get-Location).Path` before running `lean -s 32768 -M 1800 Complete.lean`. Every pure-kernel theorem depends only on `[propext, Quot.sound, Classical.choice]`.
