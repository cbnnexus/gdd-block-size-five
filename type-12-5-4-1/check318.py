#!/usr/bin/env python3
"""Independent definition-level verifier for the 5-GDD of type 12^5 4^1.

Written cleanly from the mathematical definition, CONSTRUCTION.md, and
Design12_5_4_1.lean without consulting prior verifiers or generators.
"""

from __future__ import annotations

import hashlib
import itertools
import pathlib
import re
import sys
from collections import Counter

BASE = pathlib.Path(__file__).resolve().parent

GROUPS: tuple[frozenset[int], ...] = (
    frozenset(range(0, 12)),
    frozenset(range(12, 24)),
    frozenset(range(24, 36)),
    frozenset(range(36, 48)),
    frozenset(range(48, 60)),
    frozenset(range(60, 64)),
)
ALL_POINTS = frozenset(range(64))
GROUP_OF = {x: g for g, grp in enumerate(GROUPS) for x in grp}


def check_partition() -> None:
    sizes = [len(g) for g in GROUPS]
    if sizes != [12, 12, 12, 12, 12, 4]:
        raise ValueError(f"Wrong group sizes: {sizes}")
    union = frozenset().union(*GROUPS)
    if union != ALL_POINTS or sum(sizes) != 64:
        raise ValueError("Groups do not partition 0..63")
    for i in range(len(GROUPS)):
        for j in range(i + 1, len(GROUPS)):
            if GROUPS[i] & GROUPS[j]:
                raise ValueError(f"Groups {i} and {j} overlap")


def parse_blocks_text(text: str) -> list[tuple[int, ...]]:
    lines = text.splitlines()
    if not lines:
        raise ValueError("Empty block input")
    blocks: list[tuple[int, ...]] = []
    for idx, raw in enumerate(lines, start=1):
        if raw.strip() != raw or not raw:
            raise ValueError(f"Line {idx}: blank or untrimmed line")
        parts = raw.split()
        if len(parts) != 5:
            raise ValueError(f"Line {idx}: expected 5 entries, got {len(parts)}")
        vals: list[int] = []
        for tok in parts:
            if not re.fullmatch(r"\d+", tok):
                raise ValueError(f"Line {idx}: invalid integer token {tok!r}")
            vals.append(int(tok))
        blocks.append(tuple(vals))
    return blocks


def verify_5gdd_12_5_4_1(blocks: list[tuple[int, ...]]) -> dict[str, int]:
    check_partition()
    if len(blocks) != 168:
        raise ValueError(f"Expected 168 blocks, got {len(blocks)}")

    seen_sets: set[frozenset[int]] = set()
    deg = Counter[int]()
    omitted = Counter[int]()
    pair_counts = Counter[tuple[int, int]]()
    special_fours: dict[int, list[frozenset[int]]] = {s: [] for s in GROUPS[5]}

    for idx, blk in enumerate(blocks, start=1):
        if len(blk) != 5:
            raise ValueError(f"Block {idx}: size {len(blk)} != 5")
        for x in blk:
            if not isinstance(x, int) or x < 0 or x >= 64:
                raise ValueError(f"Block {idx}: out-of-range point {x!r}")
        bset = frozenset(blk)
        if len(bset) != 5:
            raise ValueError(f"Block {idx}: duplicate point in {blk}")
        if bset in seen_sets:
            raise ValueError(f"Block {idx}: duplicate unordered block {sorted(bset)}")
        seen_sets.add(bset)

        gset = {GROUP_OF[x] for x in bset}
        if len(gset) != 5:
            raise ValueError(f"Block {idx}: hits only {len(gset)} groups: {sorted(bset)}")
        miss = ({0, 1, 2, 3, 4, 5} - gset).pop()
        omitted[miss] += 1

        for x in bset:
            deg[x] += 1
        for u, v in itertools.combinations(sorted(bset), 2):
            pair_counts[(u, v)] += 1

        spec = bset & GROUPS[5]
        if len(spec) == 1:
            s = next(iter(spec))
            special_fours[s].append(bset - spec)
        elif len(spec) > 1:
            raise ValueError(f"Block {idx}: multiple points from small group")

    # Check exact omission counts: 108 omit small team, 12 omit each large team
    if omitted[5] != 108:
        raise ValueError(f"Expected 108 blocks omitting small team, got {omitted[5]}")
    for g in range(5):
        if omitted[g] != 12:
            raise ValueError(f"Expected 12 blocks omitting G{g}, got {omitted[g]}")

    # Check exact degrees: 13 on 0..59, 15 on 60..63
    for x in range(60):
        if deg[x] != 13:
            raise ValueError(f"Point {x}: degree {deg[x]} != 13")
    for x in range(60, 64):
        if deg[x] != 15:
            raise ValueError(f"Special point {x}: degree {deg[x]} != 15")

    # Exhaustively verify all 2,016 pairs
    cross_once = 0
    intra_zero = 0
    for u in range(64):
        for v in range(u + 1, 64):
            c = pair_counts[(u, v)]
            if GROUP_OF[u] == GROUP_OF[v]:
                if c != 0:
                    raise ValueError(f"Intra-group pair ({u}, {v}) occurred {c} times")
                intra_zero += 1
            else:
                if c != 1:
                    raise ValueError(f"Cross-group pair ({u}, {v}) occurred {c} times")
                cross_once += 1

    if cross_once != 1680 or intra_zero != 336 or cross_once + intra_zero != 2016:
        raise ValueError(f"Unexpected pair tallies: cross={cross_once}, intra={intra_zero}")

    # Check each special point sees a partition of 0..59 into 15 disjoint 4-sets
    all_60_fours: set[frozenset[int]] = set()
    large_points = frozenset(range(60))
    for s in sorted(GROUPS[5]):
        fours = special_fours[s]
        if len(fours) != 15:
            raise ValueError(f"Special point {s}: expected 15 fours, got {len(fours)}")
        covered: set[int] = set()
        for f in fours:
            if len(f) != 4:
                raise ValueError(f"Special point {s}: residual block size {len(f)} != 4")
            if covered & f:
                raise ValueError(f"Special point {s}: overlapping residual blocks")
            covered |= f
            all_60_fours.add(f)
        if covered != large_points:
            raise ValueError(f"Special point {s}: residual blocks do not partition 0..59")
    if len(all_60_fours) != 60:
        raise ValueError(f"Expected 60 distinct residual 4-sets, got {len(all_60_fours)}")

    return {
        "blocks": len(seen_sets),
        "pairs_total": cross_once + intra_zero,
        "cross_pairs_once": cross_once,
        "intra_pairs_zero": intra_zero,
        "ordinary_blocks": omitted[5],
        "special_blocks": sum(omitted[g] for g in range(5)),
    }


def duodec(val: int) -> str:
    return "0123456789AB"[val % 12]


def parse_and_check_construction(md_text: str) -> list[tuple[int, ...]]:
    blocks_code = re.findall(r"~~~text\r?\n(.*?)\r?\n~~~", md_text, flags=re.S)
    if len(blocks_code) != 3:
        raise ValueError(f"Expected 3 ~~~text code blocks in CONSTRUCTION.md, found {len(blocks_code)}")

    recipe_block, diff_block, res_block = blocks_code

    # Parse recipe rows
    long_rows: list[list[int]] = []
    short_rows: list[tuple[list[int | None], list[int]]] = []
    for line in recipe_block.splitlines():
        s = line.strip()
        if not s or s.startswith("x0"):
            continue
        toks = s.split()
        if len(toks) == 6 and toks[5] == "all":
            long_rows.append([int(t) for t in toks[:5]])
        elif len(toks) == 8:
            cols: list[int | None] = [None if t == "-" else int(t) for t in toks[:5]]
            shifts = [int(t) for t in toks[5:]]
            short_rows.append((cols, shifts))
        else:
            raise ValueError(f"Unrecognized recipe line: {line!r}")

    if len(long_rows) != 9 or len(short_rows) != 5:
        raise ValueError(f"Expected 9 long and 5 short rows, got {len(long_rows)} and {len(short_rows)}")

    # Parse special-point order from prose
    m_spec = re.search(r"\(s_0,s_1,s_2,s_3\)=\((\d+),(\d+),(\d+),(\d+)\)", md_text)
    if not m_spec:
        raise ValueError("Could not locate (s_0,s_1,s_2,s_3) tuple in CONSTRUCTION.md")
    spec_order = [int(m_spec.group(k)) for k in range(1, 5)]
    if spec_order != [60, 62, 61, 63]:
        raise ValueError(f"Unexpected special point order: {spec_order}")

    # Verify short-row shift residue claim (congruent to 0, 1, 2 mod 3 in order)
    for r_idx, (cols, shifts) in enumerate(short_rows):
        if [h % 3 for h in shifts] != [0, 1, 2]:
            raise ValueError(f"Short row {r_idx}: shifts {shifts} not congruent to 0,1,2 mod 3")
        all_shifts = {(h + 3 * t) % 12 for h in shifts for t in range(4)}
        if all_shifts != set(range(12)):
            raise ValueError(f"Short row {r_idx}: shifts + 3t do not cover Z_12")
        if cols.count(None) != 1 or cols[r_idx] is not None:
            raise ValueError(f"Short row {r_idx}: expected dash only in column {r_idx}")

    # Recompute and verify difference table against CONSTRUCTION.md
    parsed_diffs: dict[tuple[int, int], tuple[str, str]] = {}
    for line in diff_block.splitlines():
        s = line.strip()
        if not s or s.startswith("ij"):
            continue
        ij, dlong, dshort = s.split()
        parsed_diffs[(int(ij[0]), int(ij[1]))] = (dlong, dshort)

    expected_pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    if sorted(parsed_diffs.keys()) != expected_pairs:
        raise ValueError("Difference table in CONSTRUCTION.md missing column pairs")

    for i, j in expected_pairs:
        calc_long = "".join(duodec(row[j] - row[i]) for row in long_rows)
        calc_short = "".join(
            duodec(cols[j] - cols[i])
            for cols, _ in short_rows
            if cols[i] is not None and cols[j] is not None
        )
        if parsed_diffs[(i, j)] != (calc_long, calc_short):
            raise ValueError(
                f"Difference table mismatch at ({i},{j}): printed={parsed_diffs[(i,j)]}, calc={(calc_long, calc_short)}"
            )
        combined = calc_long + calc_short
        if len(combined) != 12 or set(combined) != set("0123456789AB"):
            raise ValueError(f"Differences for ({i},{j}) not a complete residue system: {combined}")

    # Recompute and verify person-60 residue table against CONSTRUCTION.md
    parsed_res: dict[int, list[str]] = {}
    for line in res_block.splitlines():
        s = line.strip()
        if not s or s.startswith("team") or s.startswith("0"):
            continue
        toks = s.split()
        if len(toks) != 6 or not toks[0].startswith("G"):
            raise ValueError(f"Unexpected residue table row: {line!r}")
        parsed_res[int(toks[0][1:])] = toks[1:]

    if sorted(parsed_res.keys()) != [0, 1, 2, 3, 4]:
        raise ValueError("Residue table missing teams G0..G4")

    for team in range(5):
        calc_cells: list[str] = []
        used: list[str] = []
        for omit_idx, (cols, shifts) in enumerate(short_rows):
            if cols[team] is None:
                calc_cells.append("---")
            else:
                cell = "".join(duodec(cols[team] + h) for h in shifts)
                calc_cells.append(cell)
                used.extend(cell)
        if parsed_res[team] != calc_cells:
            raise ValueError(
                f"Residue table mismatch at G{team}: printed={parsed_res[team]}, calc={calc_cells}"
            )
        if len(used) != 12 or set(used) != set("0123456789AB"):
            raise ValueError(f"Residue table G{team} does not cover all 12 residues: {used}")

    # Verify worked example in CONSTRUCTION.md
    last_cols, last_shifts = short_rows[4]
    ex0 = sorted([12 * i + ((last_cols[i] + last_shifts[0]) % 12) for i in range(4)] + [spec_order[0]])
    ex1 = sorted([12 * i + ((last_cols[i] + last_shifts[0] + 3) % 12) for i in range(4)] + [spec_order[1]])
    if ex0 != [3, 22, 30, 43, 60] or ex1 != [6, 13, 33, 46, 62]:
        raise ValueError(f"Worked example mismatch: ex0={ex0}, ex1={ex1}")

    # Generate all 168 blocks
    gen: list[tuple[int, ...]] = []
    for row in long_rows:
        for g in range(12):
            blk = tuple(sorted(12 * i + ((row[i] + g) % 12) for i in range(5)))
            gen.append(blk)
    for cols, shifts in short_rows:
        for h in shifts:
            for t in range(4):
                shift = (h + 3 * t) % 12
                pts = [12 * i + ((cols[i] + shift) % 12) for i in range(5) if cols[i] is not None]
                pts.append(spec_order[t])
                gen.append(tuple(sorted(pts)))
    gen.sort()
    return gen


def parse_lean_blocks(lean_text: str) -> list[tuple[int, ...]]:
    m = re.search(r"def blocks\s*:\s*List \(List Pt\)\s*:=\s*\[(.*?)\n\]", lean_text, flags=re.S)
    if not m:
        raise ValueError("Could not locate def blocks in Design12_5_4_1.lean")
    rows = re.findall(r"\[([0-9,\s]+)\]", m.group(1))
    return [tuple(int(x.strip()) for x in r.split(",")) for r in rows]


def run_adversarial_tests(valid_blocks: list[tuple[int, ...]]) -> int:
    """Confirm the verifier rejects malformed inputs and degree-preserving trades."""
    cases: list[tuple[str, object]] = []

    # Text-parser malformed cases
    text_cases = [
        ("empty_text", ""),
        ("blank_line", "0 12 24 36 48\n\n1 13 25 37 49"),
        ("non_integer", "0 12 xx 36 48"),
        ("four_entries", "0 12 24 36"),
        ("six_entries", "0 12 24 36 48 60"),
        ("negative_token", "-1 12 24 36 48"),
    ]
    rejected = 0
    for name, payload in text_cases:
        try:
            parse_blocks_text(payload)
            raise AssertionError(f"Malformed text case {name!r} was NOT rejected")
        except ValueError:
            rejected += 1

    # Structural & balanced-trade mutations on block lists
    b = list(valid_blocks)
    cases.append(("missing_block", b[:-1]))
    cases.append(("extra_block", b + [(0, 12, 24, 36, 48)]))
    cases.append(("dup_block_exact", b[:-1] + [b[0]]))
    cases.append(("dup_block_reordered", b[:-1] + [tuple(reversed(b[0]))]))
    cases.append(("out_of_range_64", [(64, b[0][1], b[0][2], b[0][3], b[0][4])] + b[1:]))
    cases.append(("out_of_range_neg", [(-1, b[0][1], b[0][2], b[0][3], b[0][4])] + b[1:]))
    cases.append(("dup_point_in_block", [(b[0][0], b[0][0], b[0][2], b[0][3], b[0][4])] + b[1:]))
    cases.append(("wrong_block_len_4", [b[0][:4]] + b[1:]))
    cases.append(("intra_group_pair", [(0, 1, b[0][2], b[0][3], b[0][4])] + b[1:]))

    # Trade 1: degree-preserving swap of G0 elements between two ordinary blocks with disjoint points
    ord_indices = [i for i, blk in enumerate(b) if all(x < 60 for x in blk)]
    i1 = ord_indices[0]
    i2 = next(j for j in ord_indices[1:] if not (set(b[i1]) & set(b[j])))
    m1 = list(b)
    m1[i1] = (b[i2][0], b[i1][1], b[i1][2], b[i1][3], b[i1][4])
    m1[i2] = (b[i1][0], b[i2][1], b[i2][2], b[i2][3], b[i2][4])
    cases.append(("balanced_trade_two_ordinary_blocks", m1))

    # Trade 2: degree-preserving swap of G1 elements between two blocks containing special point 60
    s60_with_g1 = [i for i, blk in enumerate(b) if 60 in blk and any(12 <= x < 24 for x in blk)]
    j1, j2 = s60_with_g1[0], s60_with_g1[1]
    g1_1 = next(x for x in b[j1] if 12 <= x < 24)
    g1_2 = next(x for x in b[j2] if 12 <= x < 24)
    m2 = list(b)
    m2[j1] = tuple(sorted(g1_2 if x == g1_1 else x for x in b[j1]))
    m2[j2] = tuple(sorted(g1_1 if x == g1_2 else x for x in b[j2]))
    cases.append(("balanced_trade_same_special_60_preserves_partition", m2))

    # Trade 3: degree-preserving swap of special points 60 and 61 between two blocks omitting G0
    s60_omit0 = next(i for i, blk in enumerate(b) if 60 in blk and all(x >= 12 for x in blk))
    s61_omit0 = next(i for i, blk in enumerate(b) if 61 in blk and all(x >= 12 for x in blk))
    m3 = list(b)
    m3[s60_omit0] = tuple(sorted(61 if x == 60 else x for x in b[s60_omit0]))
    m3[s61_omit0] = tuple(sorted(60 if x == 61 else x for x in b[s61_omit0]))
    cases.append(("balanced_trade_swap_60_61_same_omission", m3))

    # Trade 4: degree-preserving swap of special points 60 and 61 between blocks omitting G0 and G1
    s61_omit1 = next(i for i, blk in enumerate(b) if 61 in blk and all(not (12 <= x < 24) for x in blk))
    m4 = list(b)
    m4[s60_omit0] = tuple(sorted(61 if x == 60 else x for x in b[s60_omit0]))
    m4[s61_omit1] = tuple(sorted(60 if x == 61 else x for x in b[s61_omit1]))
    cases.append(("balanced_trade_swap_60_61_diff_omission", m4))

    for name, mutated in cases:
        try:
            verify_5gdd_12_5_4_1(mutated)  # type: ignore[arg-type]
            raise AssertionError(f"Mutation case {name!r} was NOT rejected")
        except ValueError:
            rejected += 1

    return rejected


def verify_forbes_12_5_8_1() -> dict[str, int]:
    """Verify Forbes's separate 12^5 8^1 construction (AJC 87(1), 2023, pp. 8-9)."""
    # Point set {0..67}: residue classes mod 5 for {0..59} and {60..67}.
    def grp(x: int) -> int:
        return x % 5 if x < 60 else 5

    starters_12 = [
        (0, 2, 49, 51, 64),
        (0, 1, 7, 33, 59),
        (0, 4, 38, 41, 57),
        (0, 18, 19, 26, 32),
        (0, 9, 13, 31, 62),
        (0, 3, 6, 17, 65),
        (0, 8, 22, 29, 60),
        (0, 11, 42, 58, 61),
        (1, 18, 22, 39, 55),
        (1, 2, 30, 53, 66),
        (0, 16, 39, 43, 67),
        (1, 15, 34, 43, 61),
    ]
    starter_last = (0, 12, 24, 36, 48)

    def map_pt(x: int, j: int, mult: int) -> int:
        if x < 60:
            return (x + mult * j) % 60
        if x < 65:
            return ((x + j) % 5) + 60
        return ((x - 65 + j) % 3) + 65

    blocks: set[frozenset[int]] = set()
    for sb in starters_12:
        for j in range(15):
            blocks.add(frozenset(map_pt(x, j, 4) for x in sb))
    for j in range(12):
        blocks.add(frozenset(map_pt(x, j, 1) for x in starter_last))

    if len(blocks) != 192:
        raise ValueError(f"Forbes 12^5 8^1: expected 192 blocks, got {len(blocks)}")

    pairs = Counter[tuple[int, int]]()
    for blk in blocks:
        if len(blk) != 5 or len({grp(x) for x in blk}) != 5:
            raise ValueError("Forbes 12^5 8^1: invalid block")
        for u, v in itertools.combinations(sorted(blk), 2):
            pairs[(u, v)] += 1

    cross = intra = 0
    for u in range(68):
        for v in range(u + 1, 68):
            c = pairs[(u, v)]
            if grp(u) == grp(v):
                if c != 0:
                    raise ValueError(f"Forbes 12^5 8^1: intra pair ({u},{v}) count {c}")
                intra += 1
            else:
                if c != 1:
                    raise ValueError(f"Forbes 12^5 8^1: cross pair ({u},{v}) count {c}")
                cross += 1
    if cross != 1920 or intra != 358:
        raise ValueError(f"Forbes 12^5 8^1: unexpected pair counts {cross}, {intra}")
    return {"blocks": len(blocks), "cross_pairs_once": cross, "intra_pairs_zero": intra}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    blocks_path = BASE / "blocks_12_5_4_1.txt"
    md_path = BASE / "CONSTRUCTION.md"
    lean_path = BASE / "Design12_5_4_1.lean"

    file_blocks = parse_blocks_text(blocks_path.read_text(encoding="utf-8"))
    summary_file = verify_5gdd_12_5_4_1(file_blocks)

    recipe_blocks = parse_and_check_construction(md_path.read_text(encoding="utf-8"))
    summary_recipe = verify_5gdd_12_5_4_1(recipe_blocks)

    lean_blocks = parse_lean_blocks(lean_path.read_text(encoding="utf-8"))
    summary_lean = verify_5gdd_12_5_4_1(lean_blocks)

    set_file = {frozenset(b) for b in file_blocks}
    set_recipe = {frozenset(b) for b in recipe_blocks}
    set_lean = {frozenset(b) for b in lean_blocks}

    if not (set_file == set_recipe == set_lean):
        raise ValueError("Block sets disagree across txt, CONSTRUCTION.md, and Lean")
    if not (file_blocks == recipe_blocks == lean_blocks):
        raise ValueError("Ordered block lists disagree across txt, CONSTRUCTION.md, and Lean")

    rejected = run_adversarial_tests(file_blocks)
    forbes = verify_forbes_12_5_8_1()

    print("check318: PASS")
    print(f"  5-GDD(12^5 4^1) txt/recipe/lean exact match: {summary_file}")
    print(f"  Adversarial & balanced-trade mutations rejected: {rejected}/{rejected}")
    print(f"  Forbes 2023 control 12^5 8^1 verified: {forbes}")
    for p in (md_path, blocks_path, BASE / "replay.py", lean_path):
        print(f"  SHA-256 {p.name}: {sha256_file(p)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
