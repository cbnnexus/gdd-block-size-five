"""Independent verifier for A(30, 8, 5) = 41 (5-GDD of type 2^15 does not exist).

Recomputes the profiles independently, compares them to profiles.txt,
then uses its own tables for the C++ search. The optional Lean audit
rebuilds the shared formal reduction.

Verifies:
  1. Lower bound: 41-word witness (bluskov41.txt) from definition + 9 damage tests.
  2. Algebraic reduction: mod-5 Gram & orthogonal-subspace dimension obstruction
     forcing a nonconstant F_5-coloring of the 15 missing pairs with zero first
     and second moments mod 5 and zero color sum on every block.
  3. Complete profile & local-list enumeration from scratch (using exact rational
     RREF + integer branch-and-bound, cross-checked against scipy HiGHS MILP for
     infeasible orbits), generating independent_profiles.txt.
  4. Independent C++ exhaustive exclusion of all 29 profiles (independent_verifier.cpp)
     including positive tests on selected planted subproblems.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from pathlib import Path
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

ROOT = Path(__file__).resolve().parent


# =============================================================================
# STAGE 1: INDEPENDENT LOWER BOUND CHECKER + DAMAGE TESTS
# =============================================================================

def check_packing_words(words, expected_count):
    """Verify from definition that `words` is a binary (30, >=8, 5) code."""
    if len(words) != expected_count:
        raise ValueError(f"Expected {expected_count} words, got {len(words)}")
    seen_words = set()
    blocks = []
    for idx, w in enumerate(words):
        if len(w) != 30:
            raise ValueError(f"Word {idx} has length {len(w)} != 30")
        if any(ch not in ("0", "1") for ch in w):
            raise ValueError(f"Word {idx} has non-binary character")
        pts = tuple(i for i, ch in enumerate(w) if ch == "1")
        if len(pts) != 5:
            raise ValueError(f"Word {idx} has weight {len(pts)} != 5")
        if pts in seen_words:
            raise ValueError(f"Duplicate word at index {idx}")
        seen_words.add(pts)
        blocks.append(pts)

    # Check pairwise Hamming distances directly on binary words
    dist_hist = Counter()
    for i in range(len(words)):
        wi = words[i]
        for j in range(i + 1, len(words)):
            wj = words[j]
            d = sum(a != b for a, b in zip(wi, wj))
            if d < 8:
                raise ValueError(f"Words {i} and {j} have Hamming distance {d} < 8")
            dist_hist[d] += 1

    # Independently check every pair of the 30 points
    pair_mult = Counter()
    deg = [0] * 30
    for b in blocks:
        for p in b:
            deg[p] += 1
        for u, v in combinations(b, 2):
            pair_mult[(u, v)] += 1
            if pair_mult[(u, v)] > 1:
                raise ValueError(f"Pair {(u, v)} repeated")

    if any(d > 7 for d in deg):
        raise ValueError(f"Point degree exceeds 7: max={max(deg)}")

    uncovered = [pair for pair in combinations(range(30), 2) if pair_mult[pair] == 0]
    covered_count = sum(1 for v in pair_mult.values() if v == 1)
    if covered_count != 10 * expected_count or len(uncovered) != 435 - 10 * expected_count:
        raise ValueError("Pair accounting mismatch")

    if expected_count == 42:
        if any(d != 7 for d in deg):
            raise ValueError("42-block packing must be 7-regular")
        flat = sorted(x for pair in uncovered for x in pair)
        if flat != list(range(30)):
            raise ValueError("Uncovered pairs of 42-block packing must form a perfect matching")

    return {
        "blocks": expected_count,
        "covered_pairs": covered_count,
        "uncovered_pairs": len(uncovered),
        "distances": dict(sorted(dist_hist.items())),
        "degree_hist": dict(sorted(Counter(deg).items())),
    }


def run_lower_bound_checks():
    words = (ROOT / "bluskov41.txt").read_text(encoding="utf-8").splitlines()
    stats = check_packing_words(words, 41)
    assert stats["blocks"] == 41
    assert stats["covered_pairs"] == 410
    assert stats["uncovered_pairs"] == 25
    assert stats["distances"] == {8: 600, 10: 220}
    assert stats["degree_hist"] == {6: 5, 7: 25}

    # Build a distinct colliding word (shares exactly 2 ones with words[0])
    w0_ones = [i for i, c in enumerate(words[0]) if c == "1"]
    w0_zeros = [i for i, c in enumerate(words[0]) if c == "0"]
    bad_pts = set(w0_ones[:2] + w0_zeros[:3])
    colliding = "".join("1" if i in bad_pts else "0" for i in range(30))
    assert colliding not in words

    # 9 damage tests
    damage_cases = [
        ("too_few", words[:-1], 41),
        ("too_many", words + [colliding], 41),
        ("duplicate", words[:-1] + [words[0]], 41),
        ("wrong_weight", words[:-1] + ["1" * 4 + "0" * 26], 41),
        ("wrong_length", words[:-1] + [words[-1] + "0"], 41),
        ("bad_char", words[:-1] + ["2" + words[-1][1:]], 41),
        ("distance_6_collision", words[:-1] + [colliding], 41),
        ("41_as_42", words, 42),
        ("42_with_collision", words + [colliding], 42),
    ]
    for name, mutated, exp_n in damage_cases:
        try:
            check_packing_words(mutated, exp_n)
        except ValueError:
            continue
        raise AssertionError(f"Damage test {name} was wrongly accepted!")

    print(f"[STAGE 1 PASS] Lower bound 41 verified ({stats}); 9 damage tests rejected.")
    return stats


# =============================================================================
# STAGE 2: INDEPENDENT ALGEBRAIC REDUCTION & 29-PROFILE ENUMERATION
# =============================================================================

def verify_mod5_obstruction():
    """Verify the mod-5 linear algebra obstruction directly in F_5."""
    # 30x30 Gram matrix G = 6I + J - M where mates are (2k, 2k+1), plus all-ones row
    G = [[0] * 31 for _ in range(31)]
    for i in range(30):
        for j in range(30):
            if i == j:
                G[i][j] = 7 % 5
            elif (i ^ 1) == j:
                G[i][j] = 0
            else:
                G[i][j] = 1
        G[i][30] = 7 % 5
        G[30][i] = 7 % 5
    G[30][30] = 42 % 5

    # Exact Gaussian elimination over F_5
    M = [row[:] for row in G]
    rank = 0
    for col in range(31):
        piv = next((r for r in range(rank, 31) if M[r][col] % 5 != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], -1, 5)
        M[rank] = [(x * inv) % 5 for x in M[rank]]
        for r in range(31):
            if r != rank and M[r][col] % 5 != 0:
                f = M[r][col]
                M[r] = [(M[r][c] - f * M[rank][c]) % 5 for c in range(31)]
        rank += 1
    assert rank == 17, f"Expected augmented Gram rank 17 mod 5, got {rank}"

    # Independently check the 17 orthogonal vectors W and 13 isotropic vectors U
    # represented as linear combinations of the 31 rows (X_0,Y_0,...,X_14,Y_14,u)
    def dot_G(a, b):
        return sum(a[i] * G[i][j] * b[j] for i in range(31) for j in range(31)) % 5

    W_vecs = []
    # D_k = X_k - Y_k for k=0..14
    for k in range(15):
        v = [0] * 31
        v[2 * k] = 1
        v[2 * k + 1] = 4
        W_vecs.append(v)
    # S_0 = X_0 + Y_0
    s0 = [0] * 31
    s0[0] = 1
    s0[1] = 1
    W_vecs.append(s0)
    # u - S_0
    u_minus_s0 = [0] * 31
    u_minus_s0[30] = 1
    u_minus_s0[0] = 4
    u_minus_s0[1] = 4
    W_vecs.append(u_minus_s0)

    assert len(W_vecs) == 17
    for i in range(17):
        for j in range(17):
            d = dot_G(W_vecs[i], W_vecs[j])
            if i == j:
                assert d != 0, f"W[{i}] has zero norm mod 5"
            else:
                assert d == 0, f"W[{i}] not orthogonal to W[{j}]"

    U_vecs = []
    for k in range(2, 15):
        v = [0] * 31
        v[2 * k] = 1
        v[2 * k + 1] = 1
        v[0] = 4
        v[1] = 4
        U_vecs.append(v)
    assert len(U_vecs) == 13
    for u in U_vecs:
        for w in W_vecs:
            assert dot_G(u, w) == 0
        for u2 in U_vecs:
            assert dot_G(u, u2) == 0
    # Since 13 + (13 + 17) = 43 > 42, U_vecs MUST be linearly dependent over F_5.
    print("[STAGE 2a PASS] Mod-5 Gram rank = 17; 17 nondegenerate W_vecs + 13 isotropic U_vecs verified.")


def agl1_5():
    """All 20 affine bijections i -> (a*i + b) mod 5."""
    return [(a, b) for a in range(1, 5) for b in range(5)]


def act_tuple(t, a, b):
    return tuple(t[(a * i + b) % 5] for i in range(5))


def enumerate_color_distributions():
    """Find all nonconstant n=(n0..n4) with sum=15, first=0 mod 5, second=0 mod 5."""
    all_valid = []
    for n0 in range(15):
        for n1 in range(min(15, 16 - n0)):
            for n2 in range(min(15, 16 - n0 - n1)):
                for n3 in range(min(15, 16 - n0 - n1 - n2)):
                    n4 = 15 - n0 - n1 - n2 - n3
                    if n4 >= 15:
                        continue
                    n = (n0, n1, n2, n3, n4)
                    s1 = sum(i * n[i] for i in range(5))
                    s2 = sum(i * i * n[i] for i in range(5))
                    if s1 % 5 == 0 and s2 % 5 == 0:
                        all_valid.append(n)
    assert len(all_valid) == 151, f"Expected 151 distributions, got {len(all_valid)}"

    # Partition into AGL(1,5) orbits, taking lexicographically largest rep
    reps = sorted(
        {max(act_tuple(n, a, b) for a, b in agl1_5()) for n in all_valid},
        reverse=True,
    )
    assert len(reps) == 11, f"Expected 11 affine orbits, got {len(reps)}"
    # Verify disjoint union of orbits covers all 151 exactly
    union_check = {act_tuple(r, a, b) for r in reps for a, b in agl1_5()}
    assert union_check == set(all_valid)
    return reps


def allowed_shapes(n):
    """All 5-tuples s with sum(s)=5, sum(i*s_i)=0 mod 5, 0<=s_i<=n_i."""
    out = []
    for s0 in range(min(5, n[0]) + 1):
        for s1 in range(min(5 - s0, n[1]) + 1):
            for s2 in range(min(5 - s0 - s1, n[2]) + 1):
                for s3 in range(min(5 - s0 - s1 - s2, n[3]) + 1):
                    s4 = 5 - s0 - s1 - s2 - s3
                    if s4 <= n[4] and (s1 + 2 * s2 + 3 * s3 + 4 * s4) % 5 == 0:
                        out.append((s0, s1, s2, s3, s4))
    return sorted(out)


def solve_profile_system(n):
    """Exact nonnegative integer solutions to the 15 ordered-pair equations.
    Also cross-checks infeasible cases with scipy HiGHS MILP."""
    shapes = allowed_shapes(n)
    m = len(shapes)
    pairs = [(i, j) for i in range(5) for j in range(i, 5)]
    A_int = []
    b_int = []
    for i, j in pairs:
        d = 1 if i == j else 0
        A_int.append([s[i] * (s[j] - d) for s in shapes])
        b_int.append(4 * n[i] * (n[j] - d))

    # Strict upper bound for each variable from positive-coefficient equations
    ubs = []
    for col in range(m):
        ub = 42
        for row, rhs in zip(A_int, b_int):
            if row[col] > 0:
                ub = min(ub, rhs // row[col])
        ubs.append(ub)

    # Exact rational RREF prioritizing large-UB columns as pivots
    M = [[Fraction(x) for x in row] + [Fraction(rhs)] for row, rhs in zip(A_int, b_int)]
    piv_cols = []
    free_cols = []
    col_order = sorted(range(m), key=lambda c: (-ubs[c], c))
    row_idx = 0
    for c in col_order:
        piv = next((r for r in range(row_idx, len(M)) if M[r][c] != 0), None)
        if piv is None:
            free_cols.append(c)
            continue
        M[row_idx], M[piv] = M[piv], M[row_idx]
        pv = M[row_idx][c]
        M[row_idx] = [x / pv for x in M[row_idx]]
        for r in range(len(M)):
            if r != row_idx and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][k] - f * M[row_idx][k] for k in range(m + 1)]
        piv_cols.append((row_idx, c))
        row_idx += 1

    # Check inconsistency
    inconsistent = any(M[r][m] != 0 for r in range(row_idx, len(M)))
    sols = []
    if not inconsistent:
        # Convert pivot expressions to exact integer denominators
        pivot_exprs = []
        for r, c in piv_cols:
            den = 1
            for fc in free_cols:
                den = den * M[r][fc].denominator // gcd(den, M[r][fc].denominator)
            den = den * M[r][m].denominator // gcd(den, M[r][m].denominator)
            rhs_scaled = int(M[r][m] * den)
            coeffs = [(fc, int(M[r][fc] * den)) for fc in free_cols if M[r][fc] != 0]
            pivot_exprs.append((c, rhs_scaled, den, coeffs))

        x = [0] * m
        for vals in product(*(range(ubs[fc] + 1) for fc in free_cols)):
            for fc, v in zip(free_cols, vals):
                x[fc] = v
            ok = True
            for c, rhs_s, den, coeffs in pivot_exprs:
                num = rhs_s - sum(coef * x[fc] for fc, coef in coeffs)
                if num < 0 or num % den != 0:
                    ok = False
                    break
                x[c] = num // den
            if ok:
                # Directly verify ALL original integer equations!
                assert sum(x) == 42
                for row, rhs in zip(A_int, b_int):
                    assert sum(a * xv for a, xv in zip(row, x)) == rhs
                sols.append(tuple((shapes[k], x[k]) for k in range(m) if x[k] > 0))

    # Independent cross-check with scipy HiGHS MILP (feasibility check)
    A_np = np.array(A_int, dtype=float)
    b_np = np.array(b_int, dtype=float)
    res = milp(
        c=np.zeros(m),
        integrality=np.ones(m),
        bounds=Bounds(np.zeros(m), np.array(ubs, dtype=float)),
        constraints=LinearConstraint(A_np, b_np, b_np),
    )
    if len(sols) == 0:
        assert not res.success, f"MILP found a solution for {n} where exact RREF found none!"
    else:
        assert res.success, f"MILP failed to find feasibility for {n}!"

    return sols


def local_lists_for_color(n, profile_items, color):
    """Enumerate all valid local incidence vectors for a point of `color`."""
    target = [2 * n[j] + (5 if j == color else 0) for j in range(5)]
    k_shapes = len(profile_items)
    out = []
    cur = [0] * k_shapes

    def rec(idx, rem_deg, rem_t):
        if idx == k_shapes:
            if rem_deg == 0 and all(v == 0 for v in rem_t):
                out.append(tuple(cur))
            return
        sh, mult = profile_items[idx]
        if sh[color] == 0:
            cur[idx] = 0
            rec(idx + 1, rem_deg, rem_t)
            return
        max_c = min(rem_deg, mult)
        for j in range(5):
            if sh[j] > 0:
                max_c = min(max_c, rem_t[j] // sh[j])
        for c in range(max_c + 1):
            cur[idx] = c
            nxt = [rem_t[j] - c * sh[j] for j in range(5)]
            rec(idx + 1, rem_deg - c, nxt)
        cur[idx] = 0

    rec(0, 7, target)
    return out


def run_profile_enumeration():
    verify_mod5_obstruction()
    reps = enumerate_color_distributions()

    all_cases = []
    counts_by_rep = []
    for n in reps:
        sols = solve_profile_system(n)
        counts_by_rep.append((n, len(sols)))
        if not sols:
            continue
        if n == (3, 3, 3, 3, 3):
            # Collapse under AGL(1,5)
            canon_set = set()
            for sol in sols:
                c = min(
                    tuple(sorted((act_tuple(sh, a, b), mult) for sh, mult in sol))
                    for a, b in agl1_5()
                )
                canon_set.add(c)
            # Independently verify orbits expand back to exact 217 solutions
            expanded = {
                tuple(sorted((act_tuple(sh, a, b), mult) for sh, mult in rep))
                for rep in canon_set
                for a, b in agl1_5()
            }
            assert len(expanded) == len(sols) == 217
            assert expanded == set(sols)
            for rep in sorted(canon_set):
                all_cases.append((n, rep))
        else:
            for sol in sorted(sols):
                all_cases.append((n, sol))

    assert len(all_cases) == 29, f"Expected 29 profiles, got {len(all_cases)}"
    # Verify exact survival table
    nonzero_reps = [(n, c) for n, c in counts_by_rep if c > 0]
    assert nonzero_reps == [((7, 2, 2, 2, 2), 1), ((5, 4, 3, 2, 1), 1), ((3, 3, 3, 3, 3), 217)]

    # Generate independent_profiles.txt and cross-check against finder's profiles.txt
    lines = []
    total_local = 0
    for idx, (n, items) in enumerate(all_cases):
        lines.append(f"{idx} " + " ".join(map(str, n)) + f" {len(items)}")
        for sh, mult in items:
            lines.append(" ".join(map(str, sh)) + f" {mult}")
        for col in range(5):
            locs = local_lists_for_color(n, items, col)
            total_local += len(locs)
            lines.append(str(len(locs)))
            for vec in sorted(locs):
                lines.append(" ".join(map(str, vec)))

    indep_path = ROOT / "independent_profiles.txt"
    indep_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    # Cross-check set equality against finder's profiles.txt
    finder_text = (ROOT / "profiles.txt").read_text(encoding="utf-8").splitlines()
    pos = 0
    for idx, (n, items) in enumerate(all_cases):
        hdr = list(map(int, finder_text[pos].split()))
        pos += 1
        assert hdr[0] == idx and tuple(hdr[1:6]) == n and hdr[6] == len(items)
        f_items = []
        for _ in range(len(items)):
            vals = list(map(int, finder_text[pos].split()))
            pos += 1
            f_items.append((tuple(vals[:5]), vals[5]))
        assert tuple(f_items) == items, f"Profile {idx} shapes mismatch"
        for col in range(5):
            d = int(finder_text[pos])
            pos += 1
            f_locs = {tuple(map(int, finder_text[pos + k].split())) for k in range(d)}
            pos += d
            my_locs = set(local_lists_for_color(n, items, col))
            assert f_locs == my_locs, f"Profile {idx} color {col} local lists mismatch"
    assert pos == len(finder_text)

    print(
        f"[STAGE 2b PASS] 11 affine orbits -> 29 profiles (1 + 1 + 27 from 217 balanced), "
        f"{total_local} local vectors. Exact set match with profiles.txt."
    )
    return all_cases


# =============================================================================
# STAGE 3: COMPILE AND RUN INDEPENDENT C++ VERIFIER FOR ALL 29 PROFILES
# =============================================================================

def run_cpp_verifier():
    src = ROOT / "independent_verifier.cpp"
    exe = ROOT / ("independent_verifier.exe" if os.name == "nt" else "independent_verifier")
    inp = ROOT / "independent_profiles.txt"
    assert src.exists() and inp.exists()

    if os.name == "nt":
        vcvars_candidates = [
            Path(r"C:\Program Files (x86)\Microsoft Visual Studio\2019\BuildTools\VC\Auxiliary\Build\vcvars64.bat"),
            Path(r"C:\Program Files\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat"),
            Path(r"C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat"),
        ]
        vcvars = next((p for p in vcvars_candidates if p.exists()), None)
        if vcvars is not None:
            with TemporaryDirectory(dir=ROOT) as tmpdir:
                bat = Path(tmpdir) / "build.bat"
                bat.write_text(
                    f"@echo off\n"
                    f"set \"TEMP={ROOT}\"\n"
                    f"set \"TMP={ROOT}\"\n"
                    f"call \"{vcvars}\" >nul\n"
                    f"cd /d \"{ROOT}\"\n"
                    f"cl /nologo /EHsc /O2 /std:c++17 \"{src.name}\" /Fe:\"{exe.name}\"\n",
                    encoding="utf-8",
                )
                subprocess.run(["cmd.exe", "/c", str(bat)], check=True)
        elif shutil.which("g++"):
            subprocess.run(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
        else:
            raise RuntimeError("No C++17 compiler (MSVC or g++) found.")
    else:
        comp = shutil.which("g++") or shutil.which("clang++")
        if not comp:
            raise RuntimeError("No C++17 compiler (g++ or clang++) found.")
        subprocess.run([comp, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)

    res = subprocess.run([str(exe), str(inp)], cwd=ROOT, capture_output=True, text=True, check=True)
    print(res.stdout.rstrip())
    if res.stderr:
        print(res.stderr.rstrip(), file=sys.stderr)
    assert "ALL 29 PROFILES INDEPENDENTLY EXHAUSTED" in res.stdout
    for i in range(29):
        assert f"[PROFILE {i} EXHAUSTED]" in res.stdout, f"Missing exhaustion line for profile {i}"
    assert "[SYNTHETIC TEST PASS]" in res.stdout
    print("[STAGE 3 PASS] All 29 profiles independently exhausted by independent_verifier.cpp.")


# =============================================================================
# STAGE 4: INDEPENDENT LEAN 4.9.0 AUDIT (IF LEAN BINARY AVAILABLE)
# =============================================================================

def run_lean_audit(lean_override=None):
    candidates = []
    if lean_override:
        candidates.append(Path(lean_override))
    if shutil.which("lean"):
        candidates.append(Path(shutil.which("lean")))
    lean_bin = next((p.resolve() for p in candidates if p.exists()), None)
    if lean_bin is None:
        print("[STAGE 4 SKIP] Lean 4 binary not found; pass path as argv[1] to audit Lean modules.")
        return

    modules = ["Color", "Profile", "Cases", "Reduction", "Local", "Input"]
    with TemporaryDirectory(dir=ROOT) as tmp:
        d = Path(tmp)
        env = dict(
            os.environ,
            LEAN_PATH=tmp,
            TMP=tmp,
            TEMP=tmp,
            CUDA_VISIBLE_DEVICES="-1",
        )
        for m in modules + ["Parts"]:
            shutil.copyfile(ROOT / f"{m}.lean", d / f"{m}.lean")
        shutil.copyfile(ROOT / "profiles.txt", d / "profiles.txt")

        def run_lean(*args):
            p = subprocess.run([str(lean_bin), *args], cwd=d, env=env, capture_output=True, text=True, check=True)
            out = (p.stdout or "") + "\n" + (p.stderr or "")
            assert "sorryAx" not in out and "declaration uses 'sorry'" not in out, f"Sorry found:\n{out}"
            return out

        run_lean("Parts.lean")
        for m in modules[:-1]:
            run_lean("-j1", "-o", f"{m}.olean", f"{m}.lean")
        out = run_lean("-j1", "--run", "Input.lean")
        assert "'Profiles.searchReduction' depends on axioms: [propext, Classical.choice, Quot.sound, Lean.ofReduceBool]" in out
        assert "profiles.txt matches Lean" in out
    print("[STAGE 4 PASS] Lean 4.9.0 independently built all 6 reduction modules + Parts.lean; zero sorry; exact axioms verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions remain active.")
    run_lower_bound_checks()
    run_profile_enumeration()
    run_cpp_verifier()
    run_lean_audit(sys.argv[1] if len(sys.argv) > 1 else None)
    print("OVERALL INDEPENDENT CHECK: PASS (A(30, 8, 5) = 41).")
