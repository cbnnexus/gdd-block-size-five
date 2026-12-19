# No 5-GDD of type 2^15 exists

**The maximum is 41.** On 30 points, one can choose 41 five-element subsets with no repeated pair. A 42nd is impossible, even if the first 41 are chosen differently. Equivalently, the binary constant-weight code parameter **A(30,8,5) = 41**.

Christopher Nelson · Multitude Observatory - Multipass AI LLC · [ORCID](https://orcid.org/0009-0008-1359-2574)

This is a computer-assisted proof. GPT produced the argument and first implementation. Gemini wrote a separate implementation and checked the result. Both use the same mathematical reduction. **Lean checks the reduction to 29 cases. Two C++ searches exclude the cases outside Lean.** No claim of priority or independent human peer review is made.

## How the proof works

1. [Bluskov's construction](https://doi.org/10.1016/j.endm.2018.02.017) gives the lower bound. The [41 words](bluskov41.txt) are from [Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html) and its [data file](https://aeb.win.tue.nl/codes/cwc/d8/a30.8.5.41). A word marks the five members of a block with ones. Two words at distance at least eight share at most one member.
2. A point can occur in at most seven blocks because each occurrence needs four new partners. At 42 blocks everyone occurs seven times, so everyone misses exactly one partner. These 15 missing pairs would be the groups of a 5-group divisible design of type 2^15. See [Forbes, Theorem 1.2](https://arxiv.org/html/2202.13911v2). No scheduling or symmetry assumption is needed.
3. A [dimension argument modulo five](COLORING.md) forces a nonconstant coloring of the 15 pairs with color sum zero on every block. Counting pairs by color restricts the numbers of blocks of each color pattern. Up to relabeling, [29 tables](PROFILES.md) suffice. They come with 2,439 possible local count vectors across all table colors.
4. [The proof and search algorithms](PROOF.md) explain why every putative packing must appear in the searches. Neither implementation finds a completion.

## Reproduce the result

Work in a fresh writable copy of this directory. Use 64-bit tools, Python 3.10 or later, Lean **4.9.0** with its bundled library, and a C++17 compiler. The second checker also needs NumPy and SciPy with `scipy.optimize.milp`. Keep assertions enabled throughout. Omit Python's `-O`, unset `PYTHONOPTIMIZE`, and leave `NDEBUG` undefined.

### Witness and formal reduction

With Lean 4.9.0 on PATH, run

```sh
python -B check.py
lean -j1 Parts.lean
python -B replay_lean.py
```

The witness covers 410 distinct pairs. Of the 820 pairs of words, 600 have distance eight and 220 have distance ten. The Python checker rejects seven damaged inputs. [Parts.lean](Parts.lean) checks the explicit list of blocks.

The replay regenerates the tables, rebuilds six modules and runs [Input.lean](Input.lean). Look for `profiles.txt matches Lean (86944 characters with LF line endings).` If Lean is outside PATH, pass its executable path to both Python drivers that use Lean and invoke it directly for `Parts.lean`.

### First search

On a system with a POSIX shell and g++, compile all four programs as follows.

```sh
set -e
for name in zero one search cycle; do
  g++ -O3 -std=c++17 "$name.cpp" -o "$name"
done
python -B verify.py
```

On Windows, use an x64 Visual Studio developer command prompt.

```bat
cl /nologo /EHsc /O2 /std:c++17 zero.cpp
cl /nologo /EHsc /O2 /std:c++17 one.cpp
cl /nologo /EHsc /O2 /std:c++17 search.cpp
cl /nologo /EHsc /O2 /std:c++17 cycle.cpp
python -B verify.py
```

Check that each build succeeds. [verify.py](verify.py) regenerates [profiles.txt](profiles.txt), audits the color orbits, runs each program and requires all 29 profiles to finish. It ends with `All 29 profiles exhausted.` A timeout, a failed assertion, a missing case or a `FOUND` line invalidates the run.

### Separate search

```sh
python -B independent_check.py
```

[The second driver](independent_check.py) recomputes the cases by exact arithmetic, compares the local lists as sets, and feeds its own tables to [independent_verifier.cpp](independent_verifier.cpp). The SciPy feasibility check is supplementary. The driver builds the C++ program automatically with g++ or clang++ on Unix, or a detected Visual Studio installation or g++ on Windows. Require exhaustion lines for profiles 0 through 28, zero solutions and a pass for stage 4. If Lean is missing, the driver can print an overall pass while skipping stage 4. Such a run omits the Lean audit.

| Cases | Checks to compare |
| --- | --- |
| 0 | Both searches generate 3,856 projections and 212,608 partition options. |
| 1 | The first generates 578 projections and 27,392 extensions through color B. The second retains eight times as many labelings, with 4,624 projections and 219,136 extensions. Neither can add color A. |
| 2–23 and 25–27 | Compare the counts of compatible five-piece selections and completed nontransversal alignments. These are the first and third counters after the case number in the first search and `cliques` and `finals` in the second. |
| 24 | The second search avoids the first program's extra symmetry reduction. It checks 1,296 alignments for each of 559,872 surviving projections, or 725,594,112 alignments. |
| 28 | The searches traverse the cycle in opposite directions. Each reaches 16 branches counting multiplicity. No final exact cover exists. |

## Scope of the checks

[Profiles.searchReduction](Input.lean) uses `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The finite checks use `native_decide`, which relies on Lean's evaluator. Comparing the rendered tables with the input file is a runtime check. Lean does not verify the C++ parsers, the specialized searches for cases 0 and 1, the remaining symmetry arguments, or the exhaustive exclusions. A missed branch shared by both implementations could invalidate the upper bound. The second program's planted examples test selected search components and cannot prove completeness.
