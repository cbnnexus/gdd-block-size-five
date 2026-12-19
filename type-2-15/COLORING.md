# Why every packing of size 42 has a nonconstant coloring

This is a supplementary proof of the reduction used in PROOF.md. The main formal result is `Coloring.packingColors` in [Color.lean](Color.lean). The argument below uses 13 differences of group rows and avoids computing the rank of the augmented Gram matrix.

## From the packing to pairs

Take the 30 by 42 incidence matrix. A point occurs in at most seven blocks, since each occurrence uses four distinct other points. The total number of ones is 210, so every point occurs seven times. Every point misses just one other point. Missing is symmetric, so these pairs partition the points. Index the 15 pairs by 0 through 14 and call the two point rows of pair i, respectively, Xᵢ and Yᵢ.

## The dimension obstruction

Work in the 42-dimensional coordinate space over the field of five elements with the ordinary dot product. Write Sᵢ = Xᵢ + Yᵢ, Dᵢ = Xᵢ − Yᵢ and u for the all-ones row. The dot products follow from seven occurrences per point, zero meetings between mates and one between points from different groups.

| Product | Value modulo five |
|---|---|
| Sᵢ · Sⱼ | 4 for all i, j |
| Sᵢ · Dⱼ | 0 |
| Dᵢ · Dⱼ | 4 if i = j, otherwise 0 |
| u · Sᵢ | 4 |
| u · Dᵢ | 0 |
| u · u | 2 |

Take the 17 vectors D₀ through D₁₄, S₀ and u − S₀. They are mutually perpendicular with squared norms 4 for the first 16 and 3 for the last. Their span W has dimension 17 and intersects its orthogonal complement only at zero.

Now let U be spanned by the **13** vectors Sⱼ − S₀ for 2 ≤ j ≤ 14. Each of these is orthogonal to W and to every vector in U, including itself. Hence U and W meet only at zero, and U + W is contained in the orthogonal complement of U. If the 13 vectors were independent, that complement would have to contain 30 independent vectors, although its dimension would be 42 − 13 = 29.

Thus there are coefficients c₂ through c₁₄, not all zero, with ∑ cⱼ(Sⱼ − S₀) = 0. Color pair j by cⱼ for j ≥ 2, pair 0 by the negative of their sum, and pair 1 by zero. Leaving pair 1 out of the dependence ensures a nonconstant coloring. The color sum over groups is zero by construction. Each coordinate of the vector equation says that the color sum on that block is zero.

## The second moment

Lift the colors to 0 through 4. Write s for their sum and q for their sum of squares. Over the integers, the group rows have Gram matrix 10I + 4J. The squared norm of their color-weighted sum is 10q + 4s². Every coordinate is divisible by five, so the norm squared is divisible by 25. Since five divides s, it also divides q.

## Where the formal proof ends

Run `lean -j1 Color.lean` under Lean 4.9.0. Only the bundled Lean library is used. The eight axiom reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. No solver outputs or precomputed profiles are inputs.

- `Packing` specifies a list of 30 distinct points, block positions, binary incidences, five points per block, and pair multiplicity at most one. `sizeBound` and `matching` give the upper bound and missing partners. `pairing` constructs the indexing of the pairs.
- `dimension` proves the inequality on the sizes of two independent families orthogonal to one another by deleting a pivot coordinate. `dependence`, `relation` and `forced` apply it. `gram` and `coloring` give the second moment. `packingColors` combines the results starting from `Packing` and 42 blocks.
- For the resulting pair indexing, `incidenceCounts` supplies the integer counts. `classes` gives a list of exactly the groups of any one color. Choose one such list for each color. If color i has nᵢ groups and occurs aᵢ times in a block, `shapeBound` gives aᵢ ≤ nᵢ. The sum of aᵢ over the blocks is 14nᵢ by `shapeTotal`. The sum over blocks through a particular point of color j is 2nᵢ + 5[i = j] by `localRows`. Finally `ordered` gives ∑ aᵢ(aⱼ − [i = j]) = 4nᵢ(nⱼ − [i = j]), summed over all blocks.

Grouping blocks with identical color counts gives the multiplicity equations in [PROOF.md](PROOF.md). [PROFILES.md](PROFILES.md) explains how the formal proof continues through the 29 tables and local lists. The exclusions of the 29 cases are computer searches outside Lean.
