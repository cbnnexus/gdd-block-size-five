# Packing pairs by quintuples on 30 points

## Theorem

The largest family of five-element subsets of a 30-set with pairwise intersections of size at most one has size 41. Equivalently A(30,8,5) = 41, since the distance between two incidence vectors is ten minus twice the intersection size. In particular a 5-GDD of type 2^15 does not exist.

This is a proposed computer-assisted proof. Reproduction requires the finite enumerations below. It makes no assumption about automorphisms, parallel classes or the existence of a particular pair of partitions.

## Bounds

For the lower bound, check.py checks bluskov41.txt, the [41 words](https://aeb.win.tue.nl/codes/cwc/d8/a30.8.5.41) credited by [Brouwer](https://aeb.win.tue.nl/codes/Andw.html) to [I. Bluskov](https://doi.org/10.1016/j.endm.2018.02.017). There are 410 different covered pairs. Of 820 pairs of words, 600 have distance 8 and 220 have distance 10.

Call the five-sets blocks. A point occurs at most floor(29/4) = 7 times. Thus there are at most 30 times 7 divided by 5, or 42 blocks. At equality every point occurs seven times and meets all but one of the other points. The missing pairs therefore partition the points into 15 pairs called groups. Every pair from distinct groups occurs exactly once, which is precisely the group divisible design in question. See [Forbes, Theorem 1.2](https://arxiv.org/html/2202.13911v2) for the possible exception.

## A forced relation over the field of five elements

Suppose there are 42 blocks. Write N for the 30 by 42 point-block incidence matrix and M for the permutation matrix swapping the points in every group. Over the integers,

    N N^t = 6 I + J - M,

where J is all ones. The diagonal is seven. Append a row of ones to N to obtain H. Work modulo 5. The kernel of H H^t contains all vectors (v,0) constant on each group with sum zero. Indeed the last coordinate of the product is seven times that sum, and 6I-M kills such v. This subspace has dimension 14, so rank(H H^t) is at most 17. If rank(H) = r, the restriction of H to the image of H^t loses at most 42-r dimensions. Thus 2r-42 <= 17 and r <= 29. There are at least two independent relations among the 31 rows.

Every relation can be written N^t v = c 1. Summing coordinates gives 7 sum(v) = 42 c, so sum(v) = c in this field. Multiplying by N gives v_i - v_mate(i) = 7c - sum(v) = c at every point i. Reversing a pair gives c = -c, hence c = 0. Therefore all relations come from assigning the same value to both points of each group. The constant assignments occupy just one dimension since block size is five. Choose a nonconstant assignment y on the 15 groups. The group colors sum to zero, and each block has color sum zero.

Lift the colors to integer representatives, with sum S and sum of squares Q over groups. Then S is divisible by five. The squared norm of N^t v is a multiple of 25, equal by the Gram identity to 10 Q + 4 S^2. Hence Q is divisible by five too.

## From colors to 29 cases

Let n_i count groups of color i, for i from 0 through 4. The two congruences on S,Q and nonconstancy are preserved by all affine bijections of the field. These bijections preserve the zero block sum too. Generate all sorted lists of 15 colors satisfying the conditions, retaining the lexicographically largest count vector in each affine orbit. There are 11. For each, enumerate all block shapes a, where a_i points of color i occur, a_i <= n_i, the sum of entries is five, and the color sum vanishes modulo five.

The multiplicities x_a of the shapes satisfy the following ordered-pair equations for i <= j. Write d = 1 for i = j and 0 otherwise.

    sum_a x_a a_i (a_j - d) = 4 n_i (n_j - d).

In particular the diagonal excludes mates. The routines in profiles.py solve these equations by rational elimination and enumerate every integer free variable from zero to the smallest ratio of right side to its positive coefficient, rounded down. Pivot variables must be nonnegative integers. The only surviving vectors and counts of solutions are

| n | solutions | representatives |
|---|---:|---:|
| 7,2,2,2,2 | 1 | 1 |
| 5,4,3,2,1 | 1 | 1 |
| 3,3,3,3,3 | 217 | 27 |

The last reduction takes the least sorted list of nonzero shape-multiplicity pairs under the 20 affine color permutations. The generated file profiles.txt numbers these cases 0, 1 and 2 through 28. A local list at a point of color i is a multiset of seven incident shapes containing that color, bounded by their global counts. Its coordinate totals are 2 n_j + 5 [i=j], since the point sees itself seven times and misses its mate. Enumerate all such lists in nondecreasing shape order.

## Cases 0 and 1

A common completion procedure adds a missing color to a projection onto other colors. Each new point must lie on seven rows whose old point sets partition all old points, because it meets each old point once. Enumerate these partitions by covering the least uncovered point, including any empty rows as specified below. Select one such partition per new point, filling the prescribed row capacities. Two partitions may share at most one row. Branch on a row still needing points, filling its remaining slots in increasing partition index since new points have no names yet. This cannot lose a solution. These checks alone suffice for exclusion, even if a partial step leaves further conditions untested.

**Case 0, zero.cpp.** Shapes with multiplicities are 11111 x8, 20021, 20102, 21200, 22010 each x4, 30110 and 31001 each x8, 50000 x2. Delete color 0. Order the other colors cyclically as 1,3,4,2. There are eight transversal rows, four rows per directed cycle edge with two points of the source color and one of the next, eight two-point rows per opposite color pair, and two empty rows. Each of the four points of a color occurs twice in transversal rows, as verified by the unique local list for each nonzero color. Each occurs once as the singleton in rows from the preceding color.

Sort the eight transversal rows by the first color, then enumerate each remaining column, forbidding repeated pairs. Within each column label mate pairs in order of first appearance and the first member seen in a pair first. Between successive colors the uncovered neighbors of each singleton now prescribe its two predecessors. They must be from different groups and all four resulting doubletons must differ. For opposite colors the missing cross pairs directly prescribe the two-point rows. This gives 3,856 projections. Restore color 0 by the partition procedure, including any subset of the two empty rows to reach seven rows. None fills all capacities.

**Case 1, one.cpp.** Call the colors A through E in order, with 10,8,6,4,2 points. Shape indices 0 through 8 in the program refer respectively to 02120, 02201, 10220, 11111, 13100, 21200, 22010, 30110, 31001 with counts 2,2,2,8,4,8,8,4,4. Project to C,D,E. By the unique local list for E, each E point is in four CDE rows forming an injection from D into C and one CCE row on the two remaining C points. These two points cannot be mates. Label C by 0 to 5 with consecutive mate pairs and the first E point missing 0 and 2 in the injection. Name D by the C images 1,3,4,5 in that order. Try all three matchings on D and every second injection compatible with the first.

Each of the four nonmate D pairs goes into one row with one or two C points, using two of each kind of row. Enumerate the choices, forbidding repeated or mate pairs. All remaining nonmate CC and uncovered CD pairs prescribe rows of their own. Add singleton rows to reach degree seven. The resulting 578 projections exhaust the choices. Restore B and then A by the partition procedure with the capacities from the shape indices. No row needed for these steps has empty projection. There are 27,392 completions through B, none through A.

## Balanced cases

Each color has three mate pairs. In catalog.cpp a piece is the restriction of all rows to one color, recorded as a multiset of point subsets for each shape. Choose six local lists in sorted order with totals a_i x_a. Pair their points as mates, taking one representative among unpaired partners with identical lists, since they are interchangeable at this step. Decompose the twelve nonmate pairs into edges and triangles tagged by shapes using the remaining local incidences. This covers every restriction because a shape uses at most three points of this color. For each uncovered pair branch over every feasible shape and, for a triangle, every feasible third point. Singleton incidences are already determined. Canonicalize by sorting equal-shape entries after each of the 48 permutations of three mate pairs and their members, keeping the least encoding.

Every shape except 11111 uses exactly three colors. In join.cpp reject a pair of pieces only if no permutations of equal-shape entries can align their shared nontransversal rows without repeating a cross pair. Enumerate all mutually compatible selections of five pieces. In search.cpp, for each nontransversal shape fix its first participating color's entries in sorted order and independently permute both other lists. Each alignment consumes three rectangles of cross pairs per row. Branch over all choices disjoint within and across shapes. In profile 24 the three edges of each nonzero color in its unique doubleton role in a 221 shape may be ordered against color 0. The function verify24 enumerates the permutations preserving all lists for each color and asserts that all six orders occur. This uses the full permutation action on these three edges of the stabilizer of that color's piece, independently for each of the four colors.

The generated tables verify that every nontransversal shape in these balanced cases has multiplicity at most six, so the loop over multiplicities from one through six includes all of them. After these choices, all remaining cross pairs must decompose into complete graphs with one point per color. Reject edges lacking a common neighbor in a required color. Otherwise take the first remaining edge between colors 0 and 1, try every compatible triple of points of the other colors, remove its ten pairs and recurse. This exhausts profiles 2 through 27.

## Profile 28

There are twelve transversal rows and six copies of each shape with singleton color i+1 and double colors i and i+2, indices modulo five. The catalog gives three pieces per color. Each point occurs twice in transversal rows and once as the singleton. Write T_i for the list of six edges at i used with i+2, and U_i for the list used with i-2. Each list gives every point degree two.

In cycle.cpp enumerate all 3^5 selections. For each i, match T_i to U_(i+2) by a permutation P_i of the six indices. Reject overlapping rectangles. The twelve remaining pairs between i and i+2 form a bipartite graph D_i of degree two. Choose these matchings along the cycle 0,2,4,1,3,0. On each step except the closing step one can act on the newly visited color by any permutation preserving mates and both edge lists setwise. Keep the least matching in this orbit. No earlier matching involves the new color. Its singleton assignments remain free.

Write t_i for the bijection mapping each point of color i to its edge index in T_(i-1) when it acts as singleton. Its corresponding index in U_(i+1) is u_i = P_(i-1) composed with t_i. Between i and i+1 the nontransversal pairs are exactly those specified by u_i and t_(i+1). Tabulate every pair of permutations giving disjoint pairs, indexed by the complementary graph R_i.

Every transversal completion factors R_i through color i+3. At each of the six points there, match the two neighbors in D_(i+3) to the two neighbors in D_(i+1) in either order. Try all 64 combinations, rejecting duplicate pairs. For each resulting R_i retrieve all tabulated choices. Join the five relations around the cycle by enforcing u_i = P_(i-1) composed with t_i, including at closure. There are 16 surviving branches counting multiplicities. For each, test all 6^5 possible transversals against the 120 remaining pairs and perform exact cover by branching on the first uncovered pair. None succeeds. The two 60-bit halves of the pair mask together account for all 120 edges.

Thus every profile forced by a putative 42-block packing is excluded. Together with the checked lower bound this yields 41.

## Reproduction

Use Python 3.10 or later and a C++17 compiler with assertions enabled. Run from this directory. On Windows use an x64 Visual Studio developer prompt and compile each of zero.cpp, one.cpp, search.cpp and cycle.cpp with cl /EHsc /O2 /std:c++17. On Linux use e.g. g++ -O3 -std=c++17 search.cpp -o search and similarly for the other three. catalog.cpp and join.cpp are included by the other sources.

    python -B check.py
    python -B profiles.py
    ./zero 60
    ./one 60
    ./search 2 27 60
    ./cycle 60

Alternatively, after compiling, run python -B verify.py to execute the sequence with timeouts, check case numbering and key counts, recompute the augmented Gram rank and expand the affine orbits. The optional command lean Parts.lean checks the 41-block lower bound by native_decide and several arithmetic implications by omega in Lean 4.9.0. For the formal proof via a dimension argument and the reduction to the 29 inputs, see [COLORING.md](COLORING.md) and [PROFILES.md](PROFILES.md). See [README.md](README.md) for the second implementation. Both sets of final searches run outside Lean.

The last numeric argument limits seconds per case. Require an exhausted line for each requested case. A limit, assertion failure, missing case or FOUND invalidates that run. The proof rests on the algorithms and reproducible enumerations, with no external solver required for this first implementation. It has not been formally verified end to end.
