# A 5-GDD of type 18^15

**Theorem.** There exists a group divisible design of index one with
fifteen groups of size 18 and blocks of size five.

## Recipe

Use points 0 through 269 with arithmetic modulo 270. The fifteen
residue classes modulo 15 are the groups. Take the 25 rows in
`base_blocks` of [gdd_18_15.json](gdd_18_15.json), adding 2j to each
entry for j from 0 to 134. Add the translates by 2j of
(0,54,108,162,216) for j from 0 to 26. These give 25 × 135 + 27
= 3,402 blocks. The [complete list](blocks_18_15.txt) is sorted both
within each block and lexicographically across rows.

## Proof

For an ordered pair (x,y), record the parity p of x and the least
nonnegative difference d = (y − x) mod 270. Two points are on different
teams exactly when d is not divisible by 15. Each such key (p,d) occurs
on 135 ordered pairs, which are translates of one another by even shifts.
From any one occurrence there is exactly one j in 0 through 134 giving a
prescribed first point of that parity. The difference fixes the second point.

In the short blocks all points are even. Each even x is in just one
short block, determined by 2j = x mod 54. Its four partners give the
differences 54, 108, 162 and 216. Thus exactly four keys are accounted
for, with no repetitions.

The following finite test on the 25 rows verifies the remaining keys.
Here `rows` denotes just the array of 25 rows and the loops over i and j
are ordered.

```python
left = {(p, d) for p in range(2) for d in range(270)
        if d % 15 and (p or d % 54)}
for row in rows:
    assert len(row) == 5
    for i in range(5):
        for j in range(5):
            if i != j:
                left.remove((row[i] % 2, (row[j] - row[i]) % 270))
assert not left
```

There are 2 × 252 − 4 = 500 keys. All 500 removals succeed and the
set ends empty. In particular there are no repeated keys and no two
positions in any row share a group. Translation therefore covers each
ordered pair from different groups exactly once. This gives each
unordered pair once as well and rules out repeated blocks. Counting
the 252 partners of a point four per block gives 63 blocks per point.

## Reproduction

Run from this directory with Python 3.10 or later.

```text
python -I gen_gdd.py gdd_18_15.json regenerated.txt
python -I audit18.py
```

The independent audit expands the recipe afresh, compares its exact
output with the supplied list, and checks both by intersecting incidence
columns for all 36,315 pairs. It also runs eleven negative tests. The
SHA-256 of the supplied list with LF line endings is
`e859faaeff269a16f0838e05feb5149149d96f1a269b317a848fc16802c294a5`.

For a kernel verification, run `lean Verify18.lean` with Lean 4.9.0.
The file uses only Lean core. It includes the 25 rows and an inverse
table mapping regular keys to triples (row, first position, second
position). Lemmas `certified1` and `certified2` check the two directions
of this correspondence by reduction. Theorems `teamSize` and `design18`
prove the team sizes, validity of the entries, separation of the five
positions by team, and unique meeting of every cross-team pair. The
block labels are 25 × 135 full labels and 27 short labels. The file can
be regenerated with `python -I make18.py`. Lean checks the embedded data.
The link to the files on disk is outside its kernel.

## Context and scope

A. D. Forbes, [Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3),
*Australasian Journal of Combinatorics* 87 (2023), 1–11,
[Theorem 1.2](https://arxiv.org/html/2202.13911v2), includes this type
among the possible exceptions. The two-step translation follows the form of
Forbes' construction for six points per group. Ling's
[Waterloo thesis](https://uwspace.uwaterloo.ca/items/c843636e-142d-4ab8-b797-7996d832259d),
chapter 3, Lemma 44, excludes fifteen groups from its sufficient
condition at size 18. The literature search was incomplete. This is one
finite existence proof with no claim of priority, classification or
resolvability.
