# Block size five with eleven equal groups

**Theorem.** An index-one 5-GDD of type g^11 exists for every
g in {14, 18, 22, 26, 38, 58}.

In other words, split 11g people into eleven teams of g. Each block
contains five people from different teams. Every two people on different
teams share exactly one block. The designs here give explicit witnesses
for all six entries listed as possible exceptions at u = 11 in
[A. D. Forbes, *Australasian Journal of Combinatorics* 87 (2023), 1–11,
Theorem 1.2, pp. 2–3](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=2).

Size 22 already has a direct construction in [Chi Hung Alan Ling,
*Pairwise Balanced Designs and Related Codes*, University of Waterloo
PhD thesis (1996), Chapter 3, Lemma 88, pp. 101–102](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/content#page=115).
We make no priority or resolvability claim.

**Corollary, conditional on the published classification.** For positive
integer g, an index-one 5-GDD of type g^11 exists if and only if g is
even and at least 4.

Indeed, a point has 10g partners, four per block containing that point,
so g must be even. The block count is 55g²/10, integral for even g.
These meet the numerical conditions in Forbes for eleven groups.
Theorem 1.2 there excludes g = 2 and supplies all other even cases
apart from the six listed above. The six finite constructions establish
the outstanding sufficiency cases directly. Only this corollary uses
the broader classification and the result on g = 2.

## The six constructions

| g | Points | Blocks | Blocks per point | Pairs hit once | Teammate pairs missed | Construction |
|---:|---:|---:|---:|---:|---:|---|
| 14 | 154 | 1,078 | 35 | 10,780 | 1,001 | [Two layers](PROOF.md) |
| 18 | 198 | 1,782 | 45 | 17,820 | 1,683 | [Two layers](PROOF.md) |
| 22 | 242 | 2,662 | 55 | 26,620 | 2,541 | [Ling and a product construction](LING.md) |
| 26 | 286 | 3,718 | 65 | 37,180 | 3,575 | [Reflected layers](REFLECTED.md) |
| 38 | 418 | 7,942 | 95 | 79,420 | 7,733 | [Binary translations and a fill](BINARY.md) |
| 58 | 638 | 18,502 | 145 | 185,020 | 18,183 | [Lines over the field of eight elements](PLANE.md) |

The common method is to partition the eligible pairs into classes under
translations. A starter supplies a whole class as soon as each pair in
that class determines a unique translation. For 14, 18, 22 and 26 the
two layers allow most starters to be generated in pairs. At 38 a binary
translation acts on 32 ordinary members per team and on three pairs of
extra members. A small design supplies the pairs among the extra members.
The same small design occurs seven times in the construction for 58.
There the geometry partitions the pairs first, with translations used
inside the resulting pieces.

## Reproduce all 35,684 blocks

Run from this directory with Python 3.10 or later and the standard library.
Use LF line endings, including the final newline, for the numerical files.

~~~text
python verify_all.py --write
~~~

Omit `--write` for an in-memory check. The command expands `14.txt` and
`18.txt` via `generate.py`, `22.txt` and `26.txt` via `twisted.py`,
`38.txt` via `binary.py`, and the arrays in `plane.py` for 58 and the
small fill at 38. For 22 it uses the product construction. Ling's original
construction is given separately in [LING.md](LING.md).

Every output file `blocks<g>.txt` gives one sorted block per line as
five decimal integers separated by single spaces. Labels run from 0
through 11g−1 and the team is always the residue modulo 11. The program
checks SHA-256 digests, the 26 and 38 difference tables, and rejection
of 188 damaged inputs. Some mutations exchange two teammates between
blocks, preserving all replication counts.

To check a particular expanded file, run e.g. `python check.py 38 blocks38.txt`.
This verifier takes only the size and the explicit blocks. It checks the
format, label range, distinctness of teams and blocks, replication, and
all unordered pairs against the residue-class definition.

## Formal verification

Use Lean 4.9.0 with no third-party libraries. Compile the first file in
this directory, then put the directory on the Lean module search path.
For example, in PowerShell with Lean on PATH, run

~~~powershell
lean -o GeminiVerify.olean GeminiVerify.lean
$env:LEAN_PATH = (Get-Location).Path
lean -s 32768 -M 1800 Complete.lean
~~~

The first file proves existence for 14, 18 and 58. The second imports
its lemmas and proves 22 via Ling, 26 via the cyclic form of the reflected
construction, and 38 via ordered pair classes under binary and team shifts.
The size-38 proof checks 800 ordered difference keys. The 44 classes of
ordered row pairs involving an ordinary point and 36 ordered pairs of
extra rows each admit ten nonzero team differences.

Each theorem `GeminiVerify.exists_5gdd_<g>` asserts the existence of a list
with the prescribed block count, five distinct in-range labels per block
and the prescribed count for every pair of distinct labels. A repeated
block would contradict the pair condition. Lean checks embedded data.
Each theorem's printed axiom list consists of propext, Quot.sound and
Classical.choice. The Lean statements cover the six finite cases only.
