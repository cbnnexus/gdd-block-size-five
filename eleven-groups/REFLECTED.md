# Reflected starters for type 26^11

**Theorem.** There exists an index-one 5-GDD of type 26^11.

Write a label as 143l+x with layer l in {0,1} and 0 ≤ x < 143.
The team is i = x modulo 11. Within a layer and team use j = x modulo
13. The Chinese remainder theorem makes (l,i,j) unique in both directions.

Take the fifteen rows of `26.txt` and append the images of the last
eleven rows under (l,i,j) ↦ (1−l,i,−j). Equivalently, switch the layer
and multiply x by 12 modulo 143. Translate each of the resulting 26 rows
by all 143 shifts (0,t,u), adding modulo 11 and 13 respectively.

## Difference certificate

Within each layer orient a pair by making its team increment d lie
in 1 through 5. Across layers orient the pair from 0 to 1. Let z
be the resulting increment modulo 13. The table uses C for the first
four rows collectively, and a through k for rows 5 through 15, each
together with its reflected copy. Read each string from z=0 through 12.

* W at (d,z) identifies one pair with increments (d,z) in layer 0
  and one with increments (d,−z) in layer 1.
* X at (d,z) identifies one cross-layer pair with increments (d,z)
  and one with increments (−d,z).

~~~text
d    W               X
1    hfcCiCCCCjdbi   CifhafbceadCk
2    CbCigkhcaegCa   jekhfggdCciCj
3    ikfCjdgkedeaj   ChcaCbCkdjbie
4    jjdfbcdaahbhc   CiggfekkbgCaC
5    fcbgekacbhjhd   jkfdefChceiig
~~~

For example row 5 has the single layer-0 point (0,0,0).
Its four layer-1 points have (i,j) equal to (8,3), (10,4), (1,9),
(4,11). Thus a appears in X at (3,3), (1,4), (1,9), (4,11).
Reflection reverses both the layers and the sign of j. Reorienting
a reflected cross-layer pair restores the original j increment.
The C entries are counted directly across the first four rows.

These 260 differences exhaust all pairs in the starters. No team
increment is zero. For each class of eligible pairs the first endpoint
fixes the translation and the increments fix the second endpoint.
Hence every eligible pair occurs exactly once and no teammate pair
occurs. Repeated blocks would repeat pairs. The 3,718 blocks on 286
points give replication 260/4 = 65.

## Reproduction

Run `python twisted.py 26 blocks26.txt` then
`python check.py 26 blocks26.txt`. The generator verifies all differences
and orders translations by t and then u. The second command counts all
37,180 eligible and 3,575 forbidden pairs directly. The optional Lean
proof in `Complete.lean` uses the single cyclic coordinate x for the
same set of translations.
