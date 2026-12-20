# Reproducing the spectrum check

The [proof](README.md) separates the literature result, finite witnesses and two impossibility arguments. These commands use a POSIX shell in a fresh writable copy of this directory. Inspect external code before running it. Stop on any failure. A partial run or log alone cannot establish the theorem.

## Positive cases

Use Git, curl and Python 3.10 or later. The pair checker uses only the standard library.

```sh
set -eu
rev=6affd10dad834739868ca17fa30d08715e0c51a8
git clone --no-checkout https://github.com/cbnnexus/gdd-block-size-five.git source
git -C source checkout --detach "$rev"
test "$(git -C source rev-parse HEAD)" = "$rev"
test "$(git -C source rev-parse HEAD:type-2-15)" = 0694933690554ebc5cc9e6c44a63b2a7d9519f14
for id in 25340525 25356025 25366174
do
    mkdir -p "zen/$id"
    file=blocks.txt
    if test "$id" = 25366174
    then
        file=gdd-6-95.zip
    fi
    curl -fsSL "https://zenodo.org/records/$id/files/$file" -o "zen/$id/$file"
done
python -B verify.py source zen
```

Each SHA-256 in [manifest.tsv](manifest.tsv) covers raw bytes. For a plain file the two hashes coincide. For the ZIP they cover the archive and its uncompressed member separately. The verifier checks the archive digest before opening it and the member digest before parsing. We also compared all three original downloads against Zenodo's file checksums.

Each block row must contain five strictly increasing canonical decimal labels from 0 through $gu-1$ with single spaces. The file must use LF or CRLF consistently and end with a newline. Each row increments five degrees and ten pair counts. Any repeated pair fails immediately. Take the first unassigned point and all points with which it has multiplicity zero, including itself. Require exactly $g$ unassigned points, mark that team and repeat. Finally test all $\binom{gu}{2}$ entries against equality of team labels. This last test rejects a spurious partition. The verifier assumes neither a team numbering nor a group action.

Expected totals are **27 designs, 537,640 blocks and 5,376,400 cross-team pairs**. Tests include missing, duplicate and reversed manifest keys. Per design they include a damaged digest, reversed parameters, truncated and extra rows, malformed fields, repeated or out-of-range labels, duplicate blocks and a degree-preserving exchange of points between two blocks. Structural tests bypass the digest check.

## Source lists and the general implication

Read Theorem 1.2 on journal pages 2–3, including its fixed exclusions. An optional transcription check uses PyMuPDF (tested with 1.27.2). It checks the journal PDF digest, distinguishes superscripts by position and size and compares the seven products with arXiv math attributes, Python data, the manifest and the Lean lists. The HTML renderer can change. Inspect the source if extraction fails.

```sh
curl -fsSL https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf -o journal.pdf
curl -fsSL https://arxiv.org/html/2202.13911v2 -o paper.html
python -B sources.py journal.pdf paper.html
lean -j1 -o Spectrum.olean Spectrum.lean
```

Use Lean 4.9.0 with its bundled library. [Spectrum.lean](Spectrum.lean) uses a list of distinct points, team names with every occupied class of size $g$, and binary incidence columns. There are $gu$ points, hence $u$ occupied classes. The file derives both counting identities from the incidence requirements. Theorem `classification` applies to arbitrary positive $g$ and $u\ge6$. Its hypotheses include the positive part of Forbes, the 27 existence facts and both exclusions. Its reported axioms are `propext`, `Quot.sound` and `Classical.choice`. Its finite list coverage uses kernel reduction. The determinant calculation for eleven pairs is on paper.

## The fifteen-pair exclusion

Read the pinned [proof and algorithms](https://github.com/cbnnexus/gdd-block-size-five/blob/6affd10dad834739868ca17fa30d08715e0c51a8/type-2-15/PROOF.md) and [formal reduction description](https://github.com/cbnnexus/gdd-block-size-five/blob/6affd10dad834739868ca17fa30d08715e0c51a8/type-2-15/PROFILES.md). Use a C++17 compiler, NumPy and SciPy with `optimize.milp`. Keep assertions enabled. The numerical solver is supplementary. The first proof does not use it.

```sh
unset PYTHONOPTIMIZE
cp -R source/type-2-15 replay
(
    cd replay
    python -B replay_lean.py > ../reduction.log
    for name in zero one search cycle
    do
        g++ -std=c++17 -O3 "$name.cpp" -o "$name"
    done
    python -B verify.py > ../first.log
    python -B independent_check.py > ../second.log
)
python -B audit.py replay reduction.log first.log second.log
```

Require both drivers to exhaust cases 0–28, the second to report zero solutions and all four stages passing, and the generated tables to match Lean. A skipped last stage invalidates this check even if the second driver prints an overall pass. Reject any solution, timeout, missing case or failed assertion. Our replay used x64 Windows, MSVC 2019 Build Tools with `/EHsc /O2 /std:c++17`, Python 3.13.5, NumPy 2.4.6, SciPy 1.18.0 and Lean 4.9.0. See the [original build notes](https://github.com/cbnnexus/gdd-block-size-five/blob/6affd10dad834739868ca17fa30d08715e0c51a8/type-2-15/README.md) for Windows commands.

Build the formal bridge with the pinned modules on the Lean search path.

```sh
(
    cd replay
    export LEAN_PATH="$PWD"
    for m in Color Profile Cases Reduction Local Input
    do
        lean -j1 -o "$m.olean" "$m.lean"
    done
)
LEAN_PATH="$PWD:$PWD/replay" lean -j1 Bridge.lean
```

[Bridge.lean](Bridge.lean) converts the incidence definition to `Coloring.Packing`, proves length 42, applies `Profiles.searchReduction` and supplies the resulting exclusion to the general implication. In `Spectrum.combined` the external hypothesis `EmptyTables` says no packing realizes any listed table with its local restrictions. The other three hypotheses remain explicit. The imported finite checks use `native_decide`, adding `Lean.ofReduceBool` to the reported axioms. Comparing Lean's rendering to the normalized search input (86,944 characters) is a runtime check.

### What the searches must cover

With $n_i$ teams of color $i$, a shape $s$ counts block members by color. For each ordered pair of colors the sum of $s_i(s_j-[i=j])$ over blocks must equal $4n_i(n_j-[i=j])$. The seven shapes at a point of color $i$ must sum coordinatewise to $2n_j+5[i=j]$. The point itself occurs seven times and its mate is absent. The reduction covers every realizable table up to relabeling. The two drivers also recover 217 labeled balanced solutions, giving 27 representatives in addition to the two unbalanced cases.

[audit.py](audit.py) checks the normalized profile digest, both inputs including local lists as sets, the pair equations, search bounds, special-case prerequisites and counters. It independently generates all 2,439 local vectors by accumulating bounded shape counts with the required degree and coordinate totals. It rejects a damaged header, missing case and changed counter.

* **0 and 1.** In 0 each point of nonzero color has two transversal occurrences and one singleton occurrence on the incoming cycle edge. In 1 each point of the smallest color has four transversal occurrences and one occurrence with two points of the third color. Restoring a point to a projection requires its rows to cover each old point once. Empty projected rows in 0 can be added to reach seven. Sorting unnamed points within a branching step preserves all partitions. Both implementations saw 3,856 projections and 212,608 partition options in 0. In 1 they saw 578 and 4,624 projections and 27,392 and 219,136 extensions through the second color, respectively. The second keeps eight times as many labelings. Neither could finish.
* **2–27.** A color has six points in three pairs. Assign six local vectors, match mates and partition the twelve other pairs into edges and triangles. Equal local vectors are interchangeable before assigning other incidences. Relabeling within a color keeps the mate partition. Equal-shape entries are unordered. Every nontransversal shape uses three colors with multiplicity at most six. Fixing one list order leaves all permutations of the other two. Overlapping pair rectangles cannot extend. Remaining pairs must split into transversals, which can be enumerated by branching on a required edge. Counts of compatible selections and reported `finals` counters matched in all 26 cases. In 24 the first program verifies a full permutation action on three edges per nonzero color. The second projects to the four nonzero colors, counting `finals` before the triangle filter. It tested $559872\cdot6^4=725594112$ alignments after that filter.
* **28.** The two doubleton lists at each color have degree two at each point. A singleton assignment is a bijection. On the cycle of doubleton matchings, normalizing a newly visited color by its stabilizer preserves earlier edges. The closing edge has no such reduction. A transversal factorization must match the two neighbors on each side at each of six intermediate points, so the $2^6$ choices cover every possibility. Both cycle directions gave 16 branches with multiplicity. None covered the last 120 pairs by twelve transversals.

The C++ parsers, branch coverage, symmetry arguments and final exclusions are outside Lean. The two implementations share a mathematical reduction. Agreement and planted tests offer evidence, but a common omitted branch could invalidate the exclusion. The positive checks also rely on ordinary software execution. No reproof of the published general theorem or formal certification of all witnesses is claimed.
