# A 5-GDD of type 26^15

**Theorem.** There exists a group divisible design of index one with
fifteen groups of size 26 and blocks of size five.

## Recipe

Use points 0 through 389 with arithmetic modulo 390. The fifteen
residue classes modulo 15 are the groups. Take each of the 36 rows in
`base_blocks` of [gdd_26_15.json](gdd_26_15.json), adding 2j to each
entry for j from 0 to 194. Add the translates by 2j for j from 0 to 38
of each of the following two short rows.

```text
0 78 156 234 312
1 79 157 235 313
```

There are 36 times 195 plus 78 labels, giving 7,098 blocks. The
[complete list](blocks_26_15.txt) is sorted within each block and
lexicographically across rows.

## Proof

For an ordered pair (x,y), record the parity p of x and the least
nonnegative difference d = (y − x) mod 390. Two points are on different
teams exactly when d is not divisible by 15. Each such key (p,d) occurs
on 195 ordered pairs, which are translates of one another by even shifts.
From any one occurrence there is exactly one j in 0 through 194 giving a
prescribed first point of that parity. The difference fixes the second point.

The short blocks are exactly the residue classes modulo 78. Every x
lies in just one such block, where its four partners give differences
78, 156, 234 and 312. None is divisible by 15. These differences with
either parity account for eight keys in all, with no repetitions.

The following finite test on the 36 rows verifies the remaining keys.
Here `rows` denotes just the array of 36 rows and the loops over i and j
are ordered.

```python
left = {(p, d) for p in range(2) for d in range(390)
        if d % 15 and d % 78}
for row in rows:
    assert len(row) == 5
    for i in range(5):
        for j in range(5):
            if i != j:
                left.remove((row[i] % 2, (row[j] - row[i]) % 390))
assert not left
```

There are 2 × 364 − 8 = 720 keys. All 720 removals succeed and the
set ends empty. In particular there are no repeated keys and no two
positions in any row share a group. Translation therefore covers each
ordered pair from different groups exactly once. This gives each
unordered pair once as well and rules out repeated blocks. Counting
the 364 partners of a point four per block gives 91 blocks per point.

## Reproduction

With Python 3.10 or later run

```text
python -I gen_gdd.py gdd_26_15.json regenerated.txt
python -I check_gdd.py regenerated.json --selftest
python -I make26.py
```

The checker tests all 75,855 unordered pairs explicitly, verifying
70,980 cross pairs once each and 4,875 within-group pairs absent.
The SHA-256 of the supplied list with LF line endings is
`984a40a8556be5152d31e1b284e9436ac57be398ed1addad50bf06bbc5e12bcc`.

For a kernel verification, run `lean Verify26.lean` with Lean 4.9.0.
The file uses only Lean core. It includes the 36 rows and an inverse
table mapping regular keys to triples (row, first position, second
position). Lemmas `certified1` and `certified2` check the two directions
of this correspondence by reduction. Theorems `teamSize` and `design26`
prove the team sizes, validity of the entries, separation of the five
positions by team, and unique meeting of every cross-team pair. The
block labels are 36 × 195 full labels and 78 short labels. The file can
be regenerated with `python -I make26.py`. Lean checks the embedded data.
The link to the files on disk is outside its kernel.

## Context and scope

A. D. Forbes, [Group divisible designs with block size five](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=3),
*Australasian Journal of Combinatorics* 87 (2023), 1–11,
[Theorem 1.2](https://arxiv.org/html/2202.13911v2), includes this type
among the possible exceptions. The two-step translation follows the form of
Forbes' construction for six points per group. Ling's
[Waterloo thesis](https://uwspace.uwaterloo.ca/items/c843636e-142d-4ab8-b797-7996d832259d),
chapter 3, Lemma 43, excludes fifteen groups from its sufficient
condition at size 26. The literature search was incomplete. This is one
finite existence proof with no claim of priority, classification or
resolvability.
