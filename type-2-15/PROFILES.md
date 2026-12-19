# From 42 blocks to the search input

The main theorem is `Profiles.searchReduction` in [Input.lean](Input.lean), for Lean 4.9.0 without external packages. It continues the proof in [Color.lean](Color.lean) and [COLORING.md](COLORING.md). The conclusion is a **necessary condition**. It does not show that any table can be realized or that all 29 are impossible.

## What is proved

Start with `Coloring.Packing` and a block list of length 42. There are 15 missing pairs indexed by g, with members x(g) and y(g), a color c(g) per pair, a partition I into color classes, one of the 29 explicit tables p in [Cases.lean](Cases.lean), and a bijection f of the five color indices. Index i in the table denotes original color f(i).

* The five entries of p.n are the numbers of missing pairs of each color.
* A block shape has one coordinate per table color, counting its points. For **every** five-tuple s of natural numbers, the number of blocks of shape s equals p.mult(s). Unlisted shapes have count zero.
* For **both** members of every missing pair, count the blocks of each listed shape containing that member, in table order. This vector belongs to the generated list for its table color.

## Why the computation covers every packing

[Reduction.lean](Reduction.lean) regroups sums over the 15 pairs by color. A separate zero-variance argument uses the group row inner products to show that the sum of the 15 group rows is five at every block. The class sizes n sum to 15, have zero first and second moments modulo five, and have no entry 15. Each shape s sums to five, has zero first moment modulo five and is bounded by n. For colors i,j let

    B(v) = v_i (v_j - [i = j]).

The sum of B(s) over blocks is 4 B(n). Here and in the code the product is zero when v_j is zero even on the diagonal.

[Profile.lean](Profile.lean) checks a short elimination certificate. It enumerates the tuples by remaining sum. It checks that the proposed relabelings are bijections preserving the possible zero-sum shapes, and that every eligible n relabels to a covered plan. A plan supplies a few free shape counts. For each, one pair equation gives the upper bound floor(4 B(n) / B(s)) with B(s) positive. Lean proves that the resulting trials include the actual free counts. In the 7,2,2,2,2 plan two bounds of four give 25 trials. In the balanced plan the bounds are nine and five fours, giving 31,250 trials. The other nine plans each have one trial.

For each shape s a row of the certificate gives two nonnegative integer combinations P and N of pair queries and free-count queries, and a positive integer d. A free-count query for shape a has coefficient one on a and zero elsewhere. Lean checks the following identity **on every allowed column v**.

    P(v) = d [v = s] + N(v)

Summing it over blocks determines d times the multiplicity of s from the known query totals. This step is formalized by `linForm` and `isolate`. A trial that cannot satisfy the exact integer identity is impossible. An inconsistent system can also use a row for the all-zero dummy shape with a negative implied multiplicity. Lean checks that every allowed column has a row and that every surviving trial agrees with a specific table after relabeling, including the support in both directions. The proof never relies on the pivot choices, rank, arithmetic or loop bounds in [make_plans.py](make_plans.py). That script proposes the certificates and copies the target tables from profiles.txt.

[Local.lean](Local.lean) derives the local count bounds, degree seven and coordinate totals 2 n_j + 5 [i = j] for each point of color i. It proves that recursively taking every count from zero to the available multiplicity, respecting the remaining degree, color and coordinate constraints, includes the actual incidence vector. [Input.lean](Input.lean) applies this to the two points in every pair. It also tests that the certificate checker rejects a missing table, a missing row and a bound using a zero coefficient.

## Replay

From the project directory with Python 3.10+ and Lean 4.9.0, run

    python -B replay_lean.py /path/to/lean

The driver uses a temporary subdirectory here, regenerates profiles.txt and Cases.lean, checks their consistency with the stored files if present (Cases.lean is required), rebuilds all six Lean modules with one thread and compares Lean's rendering to profiles.txt after line-ending normalization. It needs no cached build or external solver. The tested file has 86,944 characters with LF endings and 2,439 local vectors in 145 lists.

The resulting axiom report for `Profiles.searchReduction` contains propext, Classical.choice, Quot.sound and Lean.ofReduceBool. The last comes from `native_decide` for the finite certificate and table checks, so this uses Lean's evaluator. The comparison of the rendered text with the input file is a runtime test. Parsing by C++, the special handling of profiles 0 and 1, all subsequent symmetries and searches, and the final exclusion of 42 remain separate proof obligations.
