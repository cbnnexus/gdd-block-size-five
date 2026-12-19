"""Independent strict parser, regenerator, and exhaustive verifier for 5-GDDs of type g^11.

Written from scratch from the mathematical definition of an index-1 5-GDD of type g^11
and the mathematical descriptions in PROOF.md, PLANE.md, and LING.md (without importing
or executing any finder verification or generation code).

Checks:
  - g = 14 (154 pts, 1078 blocks) and g = 18 (198 pts, 1782 blocks)
    - Strictly parses 14.txt and 18.txt
    - Verifies orbit/difference proof AND every entry of PROOF.md's printed W and X tables
    - Independently regenerates all blocks and compares with blocks14.txt / blocks18.txt + SHA256
  - g = 58 (638 pts, 18502 blocks)
    - Extracts the seed constants from plane.py purely via AST inspection (never executes plane.py)
    - Independently builds GF(8) = F_2[X]/(X^3 + X + 1) and checks all field axioms
    - Independently builds and exhaustively verifies the master {5,7,9}-GDD of type 8^2 6^7
    - Independently verifies all 5 local designs (grid5, grid7, grid9, fill6, fill8)
    - Independently expands all 18,502 blocks via WFC, verifies all 203,203 pairs,
      and compares with blocks58.txt + SHA256
  - Prior-art case: g = 22 (242 pts, 2662 blocks)
    - Independently verifies both reflected 22.txt (and blocks22.txt + SHA256)
      and Ling (1996) PhD Thesis Chapter 3 Lemma 88
  - Comprehensive negative controls (112 invalid/damaged inputs rejected across g in {14, 18, 22, 58}).
"""

from __future__ import annotations

import ast
import hashlib
import re
import sys
from pathlib import Path
from typing import Sequence

ROOT = Path(__file__).resolve().parent
STRICT_INT_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")


class VerificationError(Exception):
    """Raised when parsing or combinatorial verification fails."""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_int_lines_strict(
    raw: bytes,
    *,
    expected_cols: int = 5,
    expected_rows: int | None = None,
    max_val_exclusive: int | None = None,
    context: str = "input",
) -> list[tuple[int, ...]]:
    """Strictly parse LF-delimited canonical decimal integer rows."""
    if not raw:
        raise VerificationError(f"{context}: empty input")
    if b"\r" in raw:
        raise VerificationError(f"{context}: CR byte (CRLF) found; LF required")
    if raw.startswith(b"\xef\xbb\xbf"):
        raise VerificationError(f"{context}: UTF-8 BOM not allowed")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError as exc:
        raise VerificationError(f"{context}: non-ASCII bytes") from exc

    if not text.endswith("\n"):
        raise VerificationError(f"{context}: missing trailing LF")

    lines = text[:-1].split("\n")
    if expected_rows is not None and len(lines) != expected_rows:
        raise VerificationError(
            f"{context}: expected {expected_rows} rows, got {len(lines)}"
        )

    rows: list[tuple[int, ...]] = []
    for lineno, line in enumerate(lines, start=1):
        if not line:
            raise VerificationError(f"{context}:{lineno}: blank line")
        if line[0] == " " or line[-1] == " " or "  " in line or "\t" in line:
            raise VerificationError(f"{context}:{lineno}: irregular whitespace")
        parts = line.split(" ")
        if len(parts) != expected_cols:
            raise VerificationError(
                f"{context}:{lineno}: expected {expected_cols} entries, got {len(parts)}"
            )
        vals: list[int] = []
        for tok in parts:
            if not STRICT_INT_RE.match(tok):
                raise VerificationError(
                    f"{context}:{lineno}: non-canonical integer token {tok!r}"
                )
            v = int(tok)
            if max_val_exclusive is not None and not (0 <= v < max_val_exclusive):
                raise VerificationError(
                    f"{context}:{lineno}: value {v} out of range [0, {max_val_exclusive})"
                )
            vals.append(v)
        rows.append(tuple(vals))
    return rows


def verify_5gdd(
    g: int,
    blocks: Sequence[Sequence[int]],
    *,
    num_groups: int = 11,
    group_of=None,
    label: str = "",
) -> dict[str, int]:
    """Exhaustively verify an index-1 5-GDD of type g^num_groups from first principles."""
    tag = label or f"5-GDD({g}^{num_groups})"
    v = num_groups * g
    if (num_groups * (num_groups - 1) * g * g) % 20 != 0:
        raise VerificationError(f"{tag}: necessary block count condition fails")
    if ((num_groups - 1) * g) % 4 != 0:
        raise VerificationError(f"{tag}: necessary replication condition fails")

    expected_blocks = (num_groups * (num_groups - 1) * g * g) // 20
    expected_r = ((num_groups - 1) * g) // 4
    expected_eligible = (num_groups * (num_groups - 1) // 2) * g * g
    expected_forbidden = num_groups * (g * (g - 1) // 2)
    total_pairs = v * (v - 1) // 2
    assert expected_eligible + expected_forbidden == total_pairs

    if group_of is None:
        group_of = lambda x: x % num_groups

    group_sizes = [0] * num_groups
    point_group = [0] * v
    for x in range(v):
        c = group_of(x)
        if not (isinstance(c, int) and 0 <= c < num_groups):
            raise VerificationError(f"{tag}: invalid group {c} for point {x}")
        group_sizes[c] += 1
        point_group[x] = c
    if any(sz != g for sz in group_sizes):
        raise VerificationError(f"{tag}: group sizes not all {g}: {group_sizes}")

    if len(blocks) != expected_blocks:
        raise VerificationError(
            f"{tag}: expected {expected_blocks} blocks, got {len(blocks)}"
        )

    pair_counts = bytearray(v * v)
    rep_counts = [0] * v
    seen_blocks: set[tuple[int, ...]] = set()

    for idx, blk in enumerate(blocks):
        if len(blk) != 5:
            raise VerificationError(f"{tag}: block {idx} has size {len(blk)}, expected 5")
        pts = list(blk)
        for p in pts:
            if not (isinstance(p, int) and not isinstance(p, bool) and 0 <= p < v):
                raise VerificationError(f"{tag}: block {idx} has invalid point {p!r}")
        key = tuple(sorted(pts))
        if len(set(key)) != 5:
            raise VerificationError(f"{tag}: block {idx} has duplicate points: {pts}")
        if key in seen_blocks:
            raise VerificationError(f"{tag}: duplicate 5-set {key} at block {idx}")
        seen_blocks.add(key)

        teams = [point_group[p] for p in key]
        if len(set(teams)) != 5:
            raise VerificationError(
                f"{tag}: block {idx} ({key}) contains teammate pair (teams {teams})"
            )

        for p in key:
            rep_counts[p] += 1

        for i in range(5):
            a = key[i]
            row_off = a * v
            for j in range(i + 1, 5):
                b = key[j]
                cur = pair_counts[row_off + b]
                if cur >= 255:
                    raise VerificationError(f"{tag}: pair ({a},{b}) count overflow")
                pair_counts[row_off + b] = cur + 1

    for x in range(v):
        if rep_counts[x] != expected_r:
            raise VerificationError(
                f"{tag}: point {x} has replication {rep_counts[x]}, expected {expected_r}"
            )

    eligible_ok = 0
    forbidden_ok = 0
    for a in range(v):
        ga = point_group[a]
        row_off = a * v
        for b in range(a + 1, v):
            cnt = pair_counts[row_off + b]
            if ga == point_group[b]:
                if cnt != 0:
                    raise VerificationError(
                        f"{tag}: forbidden teammate pair ({a},{b}) hit {cnt} times"
                    )
                forbidden_ok += 1
            else:
                if cnt != 1:
                    raise VerificationError(
                        f"{tag}: eligible pair ({a},{b}) hit {cnt} times, expected 1"
                    )
                eligible_ok += 1

    if eligible_ok != expected_eligible or forbidden_ok != expected_forbidden:
        raise VerificationError(f"{tag}: pair accounting mismatch")

    return {
        "g": g,
        "points": v,
        "blocks": len(blocks),
        "replication": expected_r,
        "eligible_pairs": eligible_ok,
        "forbidden_pairs": forbidden_ok,
    }


# ---------------------------------------------------------------------------
# g in {14, 18} (two cyclic layers of size n = 11g/2)
# ---------------------------------------------------------------------------

def verify_proof_md_tables(proof_md: Path, g: int, starters: list[tuple[int, ...]]) -> None:
    """Parse PROOF.md W and X difference tables and check every entry against starters."""
    text = proof_md.read_text(encoding="utf-8")
    n = 11 * g // 2
    half = (n - 1) // 2

    def row_diffs(row: tuple[int, ...]):
        A = [x for x in row if x < n]
        B = [x - n for x in row if x >= n]
        wa = sorted(min((A[j] - A[i]) % n, n - (A[j] - A[i]) % n) for i in range(len(A)) for j in range(i + 1, len(A)))
        wb = sorted(min((B[j] - B[i]) % n, n - (B[j] - B[i]) % n) for i in range(len(B)) for j in range(i + 1, len(B)))
        xab = sorted((b - a) % n for a in A for b in B)
        return wa, wb, xab

    wA, wB, xAB = [], [], []
    for r in starters[:4]:
        a, b, x = row_diffs(r)
        wA += a
        wB += b
        xAB += x
    if sorted(wA) != sorted(wB):
        raise VerificationError(f"g={g}: rows 1-4 W mismatch between layers A and B")
    x_pos = sorted(d for d in xAB if d <= half)
    x_neg = sorted(n - d for d in xAB if d > half)
    if x_pos != x_neg:
        raise VerificationError(f"g={g}: rows 1-4 X not symmetric under d <-> n-d")

    expected_rows: dict[str, tuple[list[int], list[int]]] = {
        "1–4": (sorted(wA), x_pos),
    }
    for idx, r in enumerate(starters[4:], start=5):
        a, b, x = row_diffs(r)
        expected_rows[str(idx)] = (sorted(a + b), sorted(min(d, n - d) for d in x))

    m = re.search(rf"g={g}, n={n}\nRows\s+W\s+X\n((?:.+\n)+?)(?:\n|~~~)", text)
    if not m:
        raise VerificationError(f"PROOF.md: table for g={g} not found")
    table_lines = [ln for ln in m.group(1).splitlines() if ln.strip()]
    if len(table_lines) != len(expected_rows):
        raise VerificationError(f"PROOF.md: g={g} row count mismatch")
    for ln in table_lines:
        parts = ln.split()
        if len(parts) != 3:
            raise VerificationError(f"PROOF.md: unexpected table line {ln!r}")
        key, w_str, x_str = parts
        w_vals = [int(z) for z in w_str.split(",")]
        x_vals = [int(z) for z in x_str.split(",")]
        if expected_rows.get(key) != (w_vals, x_vals):
            raise VerificationError(f"PROOF.md: g={g} row {key} differs from computed diffs")


def verify_cyclic_two_layer(g: int, recipe_path: Path, blocks_path: Path, expected_sha: str) -> dict:
    """Independently verify orbit/difference proof, PROOF.md table, regenerate blocks, compare file."""
    assert g in (14, 18)
    n = 11 * g // 2
    assert n % 2 == 1 and n % 11 == 0 and n % 5 != 0
    expected_starter_rows = (g + 4) // 2

    raw_recipe = recipe_path.read_bytes()
    raw_recipe_check = raw_recipe if raw_recipe.endswith(b"\n") else raw_recipe + b"\n"
    starters = parse_int_lines_strict(
        raw_recipe_check,
        expected_cols=5,
        expected_rows=expected_starter_rows,
        max_val_exclusive=2 * n,
        context=recipe_path.name,
    )

    verify_proof_md_tables(ROOT / "PROOF.md", g, starters)

    def layer_swap(x: int) -> int:
        return x + n if x < n else x - n

    base_blocks: list[tuple[int, ...]] = list(starters) + [
        tuple(layer_swap(x) for x in row) for row in starters[4:]
    ]
    if len(base_blocks) != g:
        raise VerificationError(f"g={g}: expected {g} base blocks after swap, got {len(base_blocks)}")

    half = (n - 1) // 2
    diff_A = [0] * (half + 1)
    diff_B = [0] * (half + 1)
    diff_AB = [0] * n

    for bidx, blk in enumerate(base_blocks):
        if len(set(blk)) != 5:
            raise VerificationError(f"g={g}: duplicate point in base block {bidx}")
        A_pts = [x for x in blk if x < n]
        B_pts = [x - n for x in blk if x >= n]
        for i in range(len(A_pts)):
            for j in range(i + 1, len(A_pts)):
                d = (A_pts[j] - A_pts[i]) % n
                diff_A[min(d, n - d)] += 1
        for i in range(len(B_pts)):
            for j in range(i + 1, len(B_pts)):
                d = (B_pts[j] - B_pts[i]) % n
                diff_B[min(d, n - d)] += 1
        for a in A_pts:
            for b in B_pts:
                diff_AB[(b - a) % n] += 1

    for d in range(1, half + 1):
        want = 0 if d % 11 == 0 else 1
        if diff_A[d] != want:
            raise VerificationError(f"g={g}: layer A diff {d} count {diff_A[d]} != {want}")
        if diff_B[d] != want:
            raise VerificationError(f"g={g}: layer B diff {d} count {diff_B[d]} != {want}")
    for d in range(n):
        want = 0 if d % 11 == 0 else 1
        if diff_AB[d] != want:
            raise VerificationError(f"g={g}: cross diff {d} count {diff_AB[d]} != {want}")

    regen: list[tuple[int, ...]] = []
    for blk in base_blocks:
        for t in range(n):
            shifted = tuple(
                (x + t) % n if x < n else n + ((x - n + t) % n)
                for x in blk
            )
            regen.append(shifted)

    stats_regen = verify_5gdd(g, regen, label=f"regen-g{g}")

    actual_sha = sha256_file(blocks_path)
    if actual_sha != expected_sha:
        raise VerificationError(
            f"{blocks_path.name}: SHA256 mismatch: got {actual_sha}, expected {expected_sha}"
        )
    disk_blocks = parse_int_lines_strict(
        blocks_path.read_bytes(),
        expected_cols=5,
        expected_rows=11 * g * g // 2,
        max_val_exclusive=11 * g,
        context=blocks_path.name,
    )
    stats_disk = verify_5gdd(g, disk_blocks, label=blocks_path.name)

    if {tuple(sorted(b)) for b in regen} != {tuple(sorted(b)) for b in disk_blocks}:
        raise VerificationError(f"g={g}: regenerated block set differs from {blocks_path.name}")

    return {
        "stats": stats_regen,
        "disk_stats": stats_disk,
        "sha256": actual_sha,
        "orbit_check": "PASS",
        "proof_md_tables": "PASS",
        "exact_set_match": True,
    }


# ---------------------------------------------------------------------------
# g = 58 via truncated PG(2, 8) + WFC (AST seed extraction)
# ---------------------------------------------------------------------------

def extract_plane_seeds_via_ast(plane_py: Path) -> dict:
    """Extract the 5 literal seed arrays from plane.py using Python's AST parser
    WITHOUT executing or importing plane.py."""
    tree = ast.parse(plane_py.read_text(encoding="utf-8"), filename=str(plane_py))
    extracted: dict = {}

    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id == "seven":
                extracted["seven_matrix"] = ast.literal_eval(node.value)
        elif isinstance(node, ast.FunctionDef) and node.name == "fill":
            for sub in ast.walk(node):
                if isinstance(sub, ast.For) and isinstance(sub.iter, ast.List):
                    val = ast.literal_eval(sub.iter)
                    if val and isinstance(val[0], tuple) and len(val[0]) == 5:
                        extracted["fill8_seeds"] = val
                    elif val and isinstance(val[0], list) and val[0] and isinstance(val[0][0], tuple):
                        extracted["fill6_rot_seeds"] = val
                elif isinstance(sub, ast.ListComp):
                    for gen in sub.generators:
                        if isinstance(gen.iter, ast.Tuple):
                            val = ast.literal_eval(gen.iter)
                            if val == (2, 4, 10):
                                extracted["fill6_mults"] = val
        elif isinstance(node, ast.FunctionDef) and node.name == "grid":
            for sub in ast.walk(node):
                if isinstance(sub, ast.For) and isinstance(sub.iter, ast.List):
                    val = ast.literal_eval(sub.iter)
                    if val and isinstance(val[0], tuple) and len(val[0]) == 5:
                        extracted["grid9_seeds"] = val

    required = {"seven_matrix", "fill8_seeds", "fill6_rot_seeds", "fill6_mults", "grid9_seeds"}
    missing = required - set(extracted)
    if missing:
        raise VerificationError(f"plane.py AST extraction missing keys: {missing}")
    return extracted


def gf8_build_tables() -> tuple[list[list[int]], list[list[int]]]:
    """Build GF(8) = F_2[X]/(X^3 + X + 1) from first principles and verify field axioms."""
    poly_mod = 0b1011  # X^3 + X + 1, irreducible over F_2 (f(0)=1, f(1)=1)

    def poly_mul_mod(a: int, b: int) -> int:
        prod = 0
        for bit in range(3):
            if (b >> bit) & 1:
                prod ^= a << bit
        for deg in (4, 3):
            if (prod >> deg) & 1:
                prod ^= poly_mod << (deg - 3)
        return prod

    add_t = [[a ^ b for b in range(8)] for a in range(8)]
    mul_t = [[poly_mul_mod(a, b) for b in range(8)] for a in range(8)]

    for a in range(8):
        assert add_t[a][0] == a and add_t[a][a] == 0
        assert mul_t[a][1] == a and mul_t[a][0] == 0
        if a != 0:
            assert len([b for b in range(8) if mul_t[a][b] == 1]) == 1
        for b in range(8):
            assert add_t[a][b] == add_t[b][a] and mul_t[a][b] == mul_t[b][a]
            for c in range(8):
                assert mul_t[a][mul_t[b][c]] == mul_t[mul_t[a][b]][c]
                assert mul_t[a][add_t[b][c]] == add_t[mul_t[a][b]][mul_t[a][c]]
    return add_t, mul_t


def verify_mgdd_11(k: int, blocks: Sequence[Sequence[tuple[int, int]]], label: str) -> None:
    """Exhaustively verify a 5-MGDD on k rows x 11 teams."""
    v = k * 11
    expected_blocks = (k * (k - 1) // 2) * 11
    if len(blocks) != expected_blocks:
        raise VerificationError(f"{label}: expected {expected_blocks} blocks, got {len(blocks)}")

    counts: dict[tuple[int, int], int] = {}
    seen: set[tuple[int, ...]] = set()
    for idx, blk in enumerate(blocks):
        if len(blk) != 5:
            raise VerificationError(f"{label}: block {idx} len {len(blk)}")
        pts, rows, teams = [], set(), set()
        for r, t in blk:
            if not (0 <= r < k and 0 <= t < 11):
                raise VerificationError(f"{label}: point {(r, t)} out of range")
            rows.add(r)
            teams.add(t)
            pts.append(r * 11 + t)
        if len(rows) != 5 or len(teams) != 5:
            raise VerificationError(f"{label}: block {idx} repeats row or team: {blk}")
        key = tuple(sorted(pts))
        if key in seen:
            raise VerificationError(f"{label}: duplicate block {key}")
        seen.add(key)
        for i in range(5):
            for j in range(i + 1, 5):
                pair = (key[i], key[j])
                counts[pair] = counts.get(pair, 0) + 1

    for a in range(v):
        ra, ta = divmod(a, 11)
        for b in range(a + 1, v):
            rb, tb = divmod(b, 11)
            want = 1 if (ra != rb and ta != tb) else 0
            got = counts.get((a, b), 0)
            if got != want:
                raise VerificationError(
                    f"{label}: pair {(ra, ta)}-{(rb, tb)} count {got} != {want}"
                )


def verify_plane58(plane_py: Path, blocks_path: Path, expected_sha: str) -> dict:
    """Independently build and verify the entire g=58 construction from plane.py seeds + PLANE.md."""
    seeds = extract_plane_seeds_via_ast(plane_py)
    add_t, mul_t = gf8_build_tables()

    # 1. Master 58-point {5,7,9}-GDD of type 8^2 6^7 from GF(8)
    alpha = 2
    master_pts: list[tuple[int, int]] = []
    for x in range(8):
        sq = mul_t[x][x]
        a_sq = mul_t[alpha][sq]
        for y in range(8):
            if x == 0 or (y != sq and y != a_sq):
                master_pts.append((x, y))
    for m in range(8):
        master_pts.append((8, m))

    if len(master_pts) != 58:
        raise VerificationError(f"master_pts: expected 58, got {len(master_pts)}")

    groups: list[list[int]] = [
        [idx for idx, (x, _) in enumerate(master_pts) if x == a]
        for a in range(9)
    ]
    if [len(gr) for gr in groups] != [8, 6, 6, 6, 6, 6, 6, 6, 8]:
        raise VerificationError(f"master group sizes unexpected: {[len(gr) for gr in groups]}")

    lines: list[list[int]] = []
    size_hist: dict[int, int] = {}
    for m in range(8):
        for t in range(8):
            ln = [
                idx
                for idx, (x, y) in enumerate(master_pts)
                if (y == m if x == 8 else y == add_t[mul_t[m][x]][t])
            ]
            lines.append(ln)
            size_hist[len(ln)] = size_hist.get(len(ln), 0) + 1

    if size_hist != {5: 7, 7: 42, 9: 15}:
        raise VerificationError(f"master line size histogram unexpected: {size_hist}")

    pt_group = {p: gidx for gidx, gr in enumerate(groups) for p in gr}
    assert len(pt_group) == 58
    master_pair_cnt = [[0] * 58 for _ in range(58)]
    for ln in lines:
        if len(set(ln)) != len(ln):
            raise VerificationError("master line has duplicate point")
        for i in range(len(ln)):
            for j in range(i + 1, len(ln)):
                a, b = (ln[i], ln[j]) if ln[i] < ln[j] else (ln[j], ln[i])
                master_pair_cnt[a][b] += 1

    for a in range(58):
        for b in range(a + 1, 58):
            want = 0 if pt_group[a] == pt_group[b] else 1
            if master_pair_cnt[a][b] != want:
                raise VerificationError(f"master GDD pair ({a},{b}) count {master_pair_cnt[a][b]} != {want}")

    # 2. Local designs from AST-extracted seeds
    grid5 = [
        [(r, (b + a * r) % 11) for r in range(5)]
        for a in range(1, 11)
        for b in range(11)
    ]
    verify_mgdd_11(5, grid5, "grid5")

    seven_seeds = [
        [(r, val) for r, val in enumerate(row) if val != -1]
        for row in seeds["seven_matrix"]
    ]
    def rot7(r: int, k: int) -> int:
        return 6 if r == 6 else (r // 3) * 3 + ((r % 3 + k) % 3)

    grid7 = [
        [(rot7(r, k), (t + s) % 11) for (r, t) in seed]
        for seed in seven_seeds
        for k in range(3)
        for s in range(11)
    ]
    verify_mgdd_11(7, grid7, "grid7")

    nine_seeds = seeds["grid9_seeds"]
    diffs99 = [0] * 50
    for seed in nine_seeds:
        for i in range(5):
            for j in range(i + 1, 5):
                d = (seed[j] - seed[i]) % 99
                diffs99[min(d, 99 - d)] += 1
    for d in range(1, 50):
        want = 0 if (d % 9 == 0 or d % 11 == 0) else 1
        if diffs99[d] != want:
            raise VerificationError(f"grid9 diff {d}: got {diffs99[d]}, want {want}")
    grid9 = [
        [((x + s) % 9, (x + s) % 11) for x in seed]
        for seed in nine_seeds
        for s in range(99)
    ]
    verify_mgdd_11(9, grid9, "grid9")

    eight_seeds = seeds["fill8_seeds"]
    diffs88 = [0] * 45
    for seed in eight_seeds:
        for i in range(5):
            for j in range(i + 1, 5):
                d = (seed[j] - seed[i]) % 88
                diffs88[min(d, 88 - d)] += 1
    for d in range(1, 45):
        want = 0 if d % 11 == 0 else 1
        if diffs88[d] != want:
            raise VerificationError(f"fill8 diff {d}: got {diffs88[d]}, want {want}")
    fill8_pairs = [
        [divmod((x + s) % 88, 11) for x in seed]
        for seed in eight_seeds
        for s in range(88)
    ]
    verify_5gdd(8, [[11 * r + t for r, t in blk] for blk in fill8_pairs], label="fill8")

    six_fixed = [
        [(i, (m * mult) % 11) for i, m in enumerate((1, 4, 5, 9, 3))]
        for mult in seeds["fill6_mults"]
    ]
    six_starters = list(six_fixed)
    for seed in seeds["fill6_rot_seeds"]:
        for k in range(5):
            pow4 = pow(4, k, 11)
            six_starters.append(
                [(((r + k) % 5 if r < 5 else 5), (t * pow4) % 11) for r, t in seed]
            )
    fill6_pairs = [
        [(r, (t + s) % 11) for r, t in blk]
        for blk in six_starters
        for s in range(11)
    ]
    verify_5gdd(6, [[11 * r + t for r, t in blk] for blk in fill6_pairs], label="fill6")

    # 3. Assemble full 5-GDD(58^11) via WFC
    fills = {6: fill6_pairs, 8: fill8_pairs}
    grids = {5: grid5, 7: grid7, 9: grid9}
    regen: list[tuple[int, ...]] = []
    for gr in groups:
        for blk in fills[len(gr)]:
            regen.append(tuple(sorted(11 * gr[r] + t for r, t in blk)))
    for ln in lines:
        for blk in grids[len(ln)]:
            regen.append(tuple(sorted(11 * ln[r] + t for r, t in blk)))

    stats_regen = verify_5gdd(58, regen, label="regen-g58")

    actual_sha = sha256_file(blocks_path)
    if actual_sha != expected_sha:
        raise VerificationError(
            f"{blocks_path.name}: SHA256 mismatch: got {actual_sha}, expected {expected_sha}"
        )
    disk_blocks = parse_int_lines_strict(
        blocks_path.read_bytes(),
        expected_cols=5,
        expected_rows=18502,
        max_val_exclusive=638,
        context=blocks_path.name,
    )
    stats_disk = verify_5gdd(58, disk_blocks, label=blocks_path.name)

    if set(regen) != {tuple(sorted(b)) for b in disk_blocks}:
        raise VerificationError("g=58: regenerated block set differs from blocks58.txt")

    return {
        "stats": stats_regen,
        "disk_stats": stats_disk,
        "sha256": actual_sha,
        "master_line_hist": size_hist,
        "ingredients_verified": ["grid5", "grid7", "grid9", "fill6", "fill8"],
        "exact_set_match": True,
    }


# ---------------------------------------------------------------------------
# Prior-art g = 22: reflected 22.txt AND Ling (1996) Lemma 88
# ---------------------------------------------------------------------------

def verify_g22(recipe_path: Path, blocks_path: Path, expected_sha: str) -> dict:
    """Verify both the reflected 22.txt design and Ling (1996) Lemma 88."""
    raw = recipe_path.read_bytes()
    raw = raw if raw.endswith(b"\n") else raw + b"\n"
    starters = parse_int_lines_strict(
        raw, expected_cols=5, expected_rows=13, max_val_exclusive=242, context=recipe_path.name
    )

    def decode(x: int) -> tuple[int, int, int]:
        layer, rem = divmod(x, 121)
        j, i = divmod(rem, 11)
        return layer, i, j

    def encode(layer: int, i: int, j: int) -> int:
        return 121 * layer + (i % 11) + 11 * (j % 11)

    base = list(starters) + [
        tuple(encode(1 - layer, i, (-j) % 11) for layer, i, j in map(decode, row))
        for row in starters[4:]
    ]
    assert len(base) == 22

    regen: list[tuple[int, ...]] = [
        tuple(encode(layer, i + ti, j + tj) for layer, i, j in map(decode, row))
        for row in base
        for ti in range(11)
        for tj in range(11)
    ]

    stats_reflected = verify_5gdd(22, regen, label="regen-g22-reflected")

    actual_sha = sha256_file(blocks_path)
    if actual_sha != expected_sha:
        raise VerificationError(
            f"{blocks_path.name}: SHA256 mismatch: got {actual_sha}, expected {expected_sha}"
        )
    disk_blocks = parse_int_lines_strict(
        blocks_path.read_bytes(),
        expected_cols=5,
        expected_rows=2662,
        max_val_exclusive=242,
        context=blocks_path.name,
    )
    verify_5gdd(22, disk_blocks, label=blocks_path.name)
    if {tuple(sorted(b)) for b in regen} != {tuple(sorted(b)) for b in disk_blocks}:
        raise VerificationError("g=22: regenerated reflected blocks differ from blocks22.txt")

    # Ling (1996) PhD Thesis Ch. 3 Lemma 88 (pp. 101-102)
    assert pow(3, 5, 121) == 1
    ling_fixed = [
        (1, 3, 9, 27, 81),
        (121 + 16, 121 + 48, 121 + 23, 121 + 69, 121 + 86),
    ]
    ling_seeds = [
        (0, 1, 5, 21, 121 + 2),
        (0, 10, 121 + 4, 121 + 5, 121 + 53),
        (0, 19, 121 + 75, 121 + 87, 121 + 105),
        (0, 17, 121 + 30, 121 + 49, 121 + 91),
    ]

    def mul_shift(blk: tuple[int, ...], mult: int, shift: int) -> tuple[int, ...]:
        return tuple(121 * (x // 121) + ((x % 121) * mult + shift) % 121 for x in blk)

    for fb in ling_fixed:
        assert set(mul_shift(fb, 3, 0)) == set(fb)

    ling_base = list(ling_fixed) + [
        mul_shift(seed, pow(3, k, 121), 0) for seed in ling_seeds for k in range(5)
    ]
    ling_blocks = [mul_shift(blk, 1, t) for blk in ling_base for t in range(121)]
    stats_ling = verify_5gdd(22, ling_blocks, label="ling1996-lemma88-g22")

    return {"reflected": stats_reflected, "ling1996": stats_ling, "sha256": actual_sha}


# ---------------------------------------------------------------------------
# Negative control suite
# ---------------------------------------------------------------------------

def run_negative_controls(g: int, blocks_path: Path) -> int:
    """Verify strict parser and verifier reject every class of malformed or damaged input."""
    raw = blocks_path.read_bytes()
    valid_blocks = parse_int_lines_strict(
        raw,
        expected_cols=5,
        expected_rows=11 * g * g // 2,
        max_val_exclusive=11 * g,
        context=blocks_path.name,
    )
    lines = raw.decode("ascii").splitlines()

    def expect_reject(name: str, fn) -> None:
        try:
            fn()
        except VerificationError:
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED ({name}, g={g}): accepted invalid data!")

    def check_bytes(data: bytes) -> None:
        blks = parse_int_lines_strict(
            data,
            expected_cols=5,
            expected_rows=11 * g * g // 2,
            max_val_exclusive=11 * g,
            context="neg",
        )
        verify_5gdd(g, blks, label="neg")

    tests = 0
    malformed_cases: list[tuple[str, bytes]] = [
        ("empty", b""),
        ("crlf", raw.replace(b"\n", b"\r\n")),
        ("bom", b"\xef\xbb\xbf" + raw),
        ("no_trailing_lf", raw[:-1]),
        ("blank_line_end", raw + b"\n"),
        ("leading_space", b" " + raw),
        ("trailing_space", ("\n".join([lines[0] + " "] + lines[1:]) + "\n").encode()),
        ("double_space", ("\n".join([lines[0].replace(" ", "  ", 1)] + lines[1:]) + "\n").encode()),
        ("tab_sep", ("\n".join([lines[0].replace(" ", "\t", 1)] + lines[1:]) + "\n").encode()),
        ("non_ascii", b"\xff" + raw[1:]),
        ("leading_zero", ("\n".join(["0" + lines[0]] + lines[1:]) + "\n").encode()),
        ("negative_int", ("\n".join(["-1 " + " ".join(lines[0].split()[1:])] + lines[1:]) + "\n").encode()),
        ("alpha_token", ("\n".join(["x " + " ".join(lines[0].split()[1:])] + lines[1:]) + "\n").encode()),
        ("four_cols", ("\n".join([" ".join(lines[0].split()[:4])] + lines[1:]) + "\n").encode()),
        ("six_cols", ("\n".join([lines[0] + " 0"] + lines[1:]) + "\n").encode()),
        ("out_of_range", ("\n".join([f"{11*g} " + " ".join(lines[0].split()[1:])] + lines[1:]) + "\n").encode()),
        ("truncated_mid", raw[: len(raw) // 2]),
    ]
    for name, payload in malformed_cases:
        expect_reject(name, lambda p=payload: check_bytes(p))
        tests += 1

    expect_reject("omitted_first", lambda: verify_5gdd(g, valid_blocks[1:]))
    expect_reject("omitted_last", lambda: verify_5gdd(g, valid_blocks[:-1]))
    expect_reject("extra_dup", lambda: verify_5gdd(g, list(valid_blocks) + [valid_blocks[0]]))
    expect_reject("replaced_with_dup", lambda: verify_5gdd(g, list(valid_blocks[:-1]) + [valid_blocks[0]]))
    expect_reject(
        "replaced_with_perm_dup",
        lambda: verify_5gdd(g, list(valid_blocks[:-1]) + [tuple(reversed(valid_blocks[0]))]),
    )
    tests += 5

    b0 = list(valid_blocks[0])
    expect_reject("dup_point_in_block", lambda: verify_5gdd(g, [(b0[0], b0[0], b0[2], b0[3], b0[4])] + list(valid_blocks[1:])))
    expect_reject("teammate_pair", lambda: verify_5gdd(g, [(b0[0], (b0[0] + 11) % (11 * g), b0[2], b0[3], b0[4])] + list(valid_blocks[1:])))
    expect_reject("single_label_shift", lambda: verify_5gdd(g, [((b0[0] + 11) % (11 * g), b0[1], b0[2], b0[3], b0[4])] + list(valid_blocks[1:])))
    tests += 3

    swapped = None
    b0_teams = {p % 11: idx for idx, p in enumerate(valid_blocks[0])}
    for j in range(1, len(valid_blocks)):
        bj = valid_blocks[j]
        for pos_j, pj in enumerate(bj):
            t = pj % 11
            if t in b0_teams and valid_blocks[0][b0_teams[t]] != pj:
                pos_0 = b0_teams[t]
                p0 = valid_blocks[0][pos_0]
                nb0, nbj = list(valid_blocks[0]), list(bj)
                nb0[pos_0], nbj[pos_j] = pj, p0
                swapped = list(valid_blocks)
                swapped[0], swapped[j] = tuple(nb0), tuple(nbj)
                break
        if swapped is not None:
            break
    assert swapped is not None
    expect_reject("replication_preserving_swap", lambda: verify_5gdd(g, swapped))
    expect_reject("bool_point", lambda: verify_5gdd(g, [(True, b0[1], b0[2], b0[3], b0[4])] + list(valid_blocks[1:])))
    expect_reject("out_of_range_direct", lambda: verify_5gdd(g, [(11 * g, b0[1], b0[2], b0[3], b0[4])] + list(valid_blocks[1:])))
    tests += 3

    return tests


def main() -> int:
    print("=== Independent Verification of 5-GDD(g^11) (Gemini Checker) ===")

    r14 = verify_cyclic_two_layer(
        14,
        ROOT / "14.txt",
        ROOT / "blocks14.txt",
        "992a0c8d3b14eed0ab49d22f036dd6fd3dc3b198a6ee362601c30b1938d6a20c",
    )
    print(f"[PASS] g=14: {r14['stats']} sha256={r14['sha256'][:16]}... PROOF.md={r14['proof_md_tables']}")

    r18 = verify_cyclic_two_layer(
        18,
        ROOT / "18.txt",
        ROOT / "blocks18.txt",
        "ac65091d79716ca07125acf1389b1e2eb2a66900dac5b013cd43417020a8f795",
    )
    print(f"[PASS] g=18: {r18['stats']} sha256={r18['sha256'][:16]}... PROOF.md={r18['proof_md_tables']}")

    r22 = verify_g22(
        ROOT / "22.txt",
        ROOT / "blocks22.txt",
        "1dd82f1557034d1d71e1d822faa19f71ed2459e3313da85babfd2adc1e04893e",
    )
    print(f"[PASS] g=22 (reflected):  {r22['reflected']} sha256={r22['sha256'][:16]}...")
    print(f"[PASS] g=22 (Ling 1996):  {r22['ling1996']}")

    r58 = verify_plane58(
        ROOT / "plane.py",
        ROOT / "blocks58.txt",
        "4f6f21d87b24482d9fc15ddc65b006f30dc94e5c2893859d56df60ceab6655a2",
    )
    print(f"[PASS] g=58: {r58['stats']} sha256={r58['sha256'][:16]}...")
    print(f"       master line histogram={r58['master_line_hist']}, ingredients={r58['ingredients_verified']}")

    total_neg = 0
    for g, fn in [(14, "blocks14.txt"), (18, "blocks18.txt"), (22, "blocks22.txt"), (58, "blocks58.txt")]:
        cnt = run_negative_controls(g, ROOT / fn)
        print(f"[PASS] Negative controls g={g}: {cnt}/{cnt} invalid inputs rejected")
        total_neg += cnt

    print(f"ALL CHECKS PASSED (total negative controls rejected: {total_neg}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
