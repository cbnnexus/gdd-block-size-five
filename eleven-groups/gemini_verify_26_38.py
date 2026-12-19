#!/usr/bin/env python3
"""Independent Gemini verifier for index-one 5-GDDs of types 26^11 and 38^11.

Built from scratch solely from the mathematical definitions in:
  - REFLECTED.md + 26.txt (for 26^11)
  - BINARY.md + 38.txt (for 38^11)
without importing or reusing any finder code (twisted.py, binary.py, plane.py,
check.py, verify_all.py, Complete.lean).

Checks performed:
  1. Strict raw-file parsing (LF-only, exact whitespace, range and format checks)
     for 26.txt, 38.txt, blocks26.txt, blocks38.txt.
  2. Independent regeneration of all 3,718 blocks for 26^11 and all 7,942 blocks
     for 38^11 from the prose recipes + raw seed files.
  3. Complete orbit/difference certificate verification for both constructions:
     - 26^11: CRT equivalence, reflection involution, all 260 starter pair
       differences, exact reproduction of the W/X table in REFLECTED.md.
     - 38^11: parity-extended left rotation R (linearity, R^5=id), S^5=id,
       invariance of rows 1-2 under S, exact reproduction of the D-value
       partition of 0..31 in BINARY.md, all 160 ordinary + 60 mixed difference
       classes, and all 180 extra-extra difference classes of the 6-row fill.
  4. Independent exhaustive pair verification directly from the definition of
     an index-one 5-GDD of type g^11 (11g^2/2 distinct 5-sets on 0..11g-1,
     team = label mod 11, replication 5g/2, every one of 55g^2 eligible cross-team
     pairs hit exactly once, zero hits on all 11g(g-1)/2 teammate pairs).
  5. Exact match and SHA-256 verification against blocks26.txt and blocks38.txt.
  6. Comprehensive negative-control test suite (damaged/malformed/mutated inputs
     including replication-preserving teammate swaps, duplicates, omissions,
     CRLF, extra spaces, out-of-range labels, and corrupted seed rows).
"""

from __future__ import annotations

import hashlib
import os
import re
import sys
from pathlib import Path
from typing import Iterable, List, Sequence, Set, Tuple

U = 11  # number of teams (groups)
K = 5   # block size


class VerificationError(ValueError):
    """Raised when strict parsing or combinatorial verification fails."""


# ---------------------------------------------------------------------------
# 1. Strict raw byte / text helpers
# ---------------------------------------------------------------------------

def read_strict_lf_lines(raw: bytes, name: str) -> List[str]:
    """Decode ASCII/UTF-8 text strictly requiring LF line endings and final LF."""
    if b"\r" in raw:
        raise VerificationError(f"{name}: contains CR (non-LF line ending)")
    if not raw:
        raise VerificationError(f"{name}: empty file")
    if not raw.endswith(b"\n"):
        raise VerificationError(f"{name}: missing trailing LF")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError as exc:
        raise VerificationError(f"{name}: non-ASCII byte: {exc}") from exc
    lines = text.split("\n")[:-1]
    if not lines:
        raise VerificationError(f"{name}: no lines")
    return lines


INT_TOKEN_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")
SIGNED_INT_TOKEN_RE = re.compile(r"^(?:-1|0|[1-9][0-9]*)$")


def parse_strict_int_line(line: str, expected_len: int, allow_neg_one: bool, ctx: str) -> Tuple[int, ...]:
    """Parse exact single-space-separated integers with no leading/trailing spaces."""
    if line != line.strip() or "  " in line or "\t" in line:
        raise VerificationError(f"{ctx}: irregular whitespace in {line!r}")
    parts = line.split(" ")
    if len(parts) != expected_len:
        raise VerificationError(f"{ctx}: expected {expected_len} tokens, got {len(parts)}")
    pat = SIGNED_INT_TOKEN_RE if allow_neg_one else INT_TOKEN_RE
    vals: List[int] = []
    for tok in parts:
        if not pat.match(tok):
            raise VerificationError(f"{ctx}: invalid integer token {tok!r}")
        vals.append(int(tok))
    return tuple(vals)


# ---------------------------------------------------------------------------
# 2. Independent exhaustive 5-GDD verifier (from definition only)
# ---------------------------------------------------------------------------

def verify_5gdd_blocks_strict(
    g: int,
    blocks: Sequence[Sequence[int]],
    require_sorted_block: bool = True,
) -> dict:
    """Exhaustively check that `blocks` is an index-1 5-GDD of type g^11.

    Point set: {0, 1, ..., 11g - 1}.
    Groups (teams): G_t = {x : x mod 11 == t} for t in 0..10.
    """
    if g <= 0 or g % 2 != 0:
        raise VerificationError(f"invalid group size g={g}")
    n = U * g
    expected_blocks = U * g * g // 2
    expected_rep = K * g // 2
    expected_eligible_pairs = (U * (U - 1) // 2) * g * g
    expected_teammate_pairs = U * g * (g - 1) // 2

    if len(blocks) != expected_blocks:
        raise VerificationError(
            f"g={g}: expected {expected_blocks} blocks, got {len(blocks)}"
        )

    seen_blocks: Set[Tuple[int, ...]] = set()
    rep = [0] * n
    # Flat upper-triangular pair hit counter: pair (a, b) with 0 <= a < b < n
    pair_hits = bytearray(n * n)

    for idx, blk in enumerate(blocks):
        if len(blk) != K:
            raise VerificationError(f"g={g} block {idx}: size {len(blk)} != {K}")
        if require_sorted_block and list(blk) != sorted(blk):
            raise VerificationError(f"g={g} block {idx}: not strictly sorted: {blk}")
        canon = tuple(sorted(blk))
        if len(set(canon)) != K:
            raise VerificationError(f"g={g} block {idx}: duplicate point in {blk}")
        for x in canon:
            if not (0 <= x < n):
                raise VerificationError(f"g={g} block {idx}: point {x} out of range 0..{n-1}")
        teams = [x % U for x in canon]
        if len(set(teams)) != K:
            raise VerificationError(f"g={g} block {idx}: teammate collision in {canon}")
        if canon in seen_blocks:
            raise VerificationError(f"g={g} block {idx}: duplicate block {canon}")
        seen_blocks.add(canon)

        for x in canon:
            rep[x] += 1
        for i in range(K):
            a = canon[i]
            base = a * n
            for j in range(i + 1, K):
                b = canon[j]
                pos = base + b
                if pair_hits[pos] >= 255:
                    raise VerificationError(f"g={g}: overflow on pair ({a},{b})")
                pair_hits[pos] += 1

    # Check replication for every single point
    for x in range(n):
        if rep[x] != expected_rep:
            raise VerificationError(
                f"g={g}: point {x} has replication {rep[x]} != {expected_rep}"
            )

    # Exhaustive check over ALL n*(n-1)/2 unordered pairs
    eligible_ok = 0
    teammate_zero = 0
    for a in range(n):
        ta = a % U
        base = a * n
        for b in range(a + 1, n):
            hits = pair_hits[base + b]
            if ta == b % U:
                if hits != 0:
                    raise VerificationError(
                        f"g={g}: teammate pair ({a},{b}) hit {hits} times (expected 0)"
                    )
                teammate_zero += 1
            else:
                if hits != 1:
                    raise VerificationError(
                        f"g={g}: eligible pair ({a},{b}) hit {hits} times (expected 1)"
                    )
                eligible_ok += 1

    if eligible_ok != expected_eligible_pairs:
        raise VerificationError(
            f"g={g}: eligible pair count mismatch {eligible_ok} != {expected_eligible_pairs}"
        )
    if teammate_zero != expected_teammate_pairs:
        raise VerificationError(
            f"g={g}: teammate pair count mismatch {teammate_zero} != {expected_teammate_pairs}"
        )

    return {
        "g": g,
        "points": n,
        "blocks": len(blocks),
        "replication": expected_rep,
        "eligible_pairs_hit_once": eligible_ok,
        "teammate_pairs_hit_zero": teammate_zero,
    }


def parse_blocks_file_bytes(raw: bytes, g: int, name: str) -> List[Tuple[int, ...]]:
    """Strictly parse a blocks<g>.txt byte payload."""
    lines = read_strict_lf_lines(raw, name)
    expected_blocks = U * g * g // 2
    if len(lines) != expected_blocks:
        raise VerificationError(
            f"{name}: expected {expected_blocks} lines, got {len(lines)}"
        )
    blocks: List[Tuple[int, ...]] = []
    for idx, line in enumerate(lines):
        blk = parse_strict_int_line(line, K, allow_neg_one=False, ctx=f"{name}:{idx+1}")
        blocks.append(blk)
    return blocks


def format_blocks_bytes(blocks: Sequence[Sequence[int]]) -> bytes:
    """Format blocks as strict LF ASCII bytes, one sorted 5-tuple per line."""
    return ("".join(" ".join(str(x) for x in b) + "\n" for b in blocks)).encode("ascii")


# ---------------------------------------------------------------------------
# 3. Independent regenerator & orbit certificate for 26^11 (REFLECTED.md)
# ---------------------------------------------------------------------------

EXPECTED_REFLECTED_WX = {
    1: ("hfcCiCCCCjdbi", "CifhafbceadCk"),
    2: ("CbCigkhcaegCa", "jekhfggdCciCj"),
    3: ("ikfCjdgkedeaj", "ChcaCbCkdjbie"),
    4: ("jjdfbcdaahbhc", "CiggfekkbgCaC"),
    5: ("fcbgekacbhjhd", "jkfdefChceiig"),
}


def parse_26_seeds(raw: bytes) -> List[Tuple[int, ...]]:
    lines = read_strict_lf_lines(raw, "26.txt")
    if len(lines) != 15:
        raise VerificationError(f"26.txt: expected 15 rows, got {len(lines)}")
    rows: List[Tuple[int, ...]] = []
    for idx, line in enumerate(lines):
        row = parse_strict_int_line(line, K, allow_neg_one=False, ctx=f"26.txt:{idx+1}")
        for x in row:
            if not (0 <= x < 286):
                raise VerificationError(f"26.txt:{idx+1}: label {x} out of 0..285")
        if len(set(row)) != K:
            raise VerificationError(f"26.txt:{idx+1}: duplicate label")
        rows.append(row)
    return rows


def crt_encode_143(i: int, j: int) -> int:
    # 78 = 1 mod 11, 0 mod 13; 66 = 0 mod 11, 1 mod 13
    return (78 * i + 66 * j) % 143


def label_to_lij_26(lbl: int) -> Tuple[int, int, int]:
    l = lbl // 143
    x = lbl % 143
    return (l, x % 11, x % 13)


def lij_to_label_26(l: int, i: int, j: int) -> int:
    return 143 * l + crt_encode_143(i % 11, j % 13)


def reflect_label_26(lbl: int) -> int:
    l, i, j = label_to_lij_26(lbl)
    via_lij = lij_to_label_26(1 - l, i, (-j) % 13)
    # Cross-check equivalence stated in REFLECTED.md: switch layer and multiply x by 12 mod 143
    via_mul12 = 143 * (1 - l) + ((lbl % 143) * 12) % 143
    if via_lij != via_mul12:
        raise VerificationError(f"CRT/mul12 mismatch at {lbl}: {via_lij} != {via_mul12}")
    return via_lij


def regenerate_26(seeds: Sequence[Tuple[int, ...]]) -> Tuple[List[Tuple[int, ...]], dict]:
    """Independently verify difference certificate and regenerate all 3,718 blocks for 26^11."""
    if len(seeds) != 15:
        raise VerificationError(f"26^11: expected 15 seed rows, got {len(seeds)}")

    # Verify CRT bijection on all 286 points
    for lbl in range(286):
        l, i, j = label_to_lij_26(lbl)
        if lij_to_label_26(l, i, j) != lbl:
            raise VerificationError(f"CRT inverse failed on {lbl}")
        if lbl % 11 != i:
            raise VerificationError(f"Team residue failed on {lbl}")
        if reflect_label_26(reflect_label_26(lbl)) != lbl:
            raise VerificationError(f"Reflection not involution on {lbl}")

    # Build 26 starters: 15 rows + reflected copies of rows 5..15 (0-based 4..14)
    starters: List[Tuple[int, ...]] = list(seeds)
    for r in seeds[4:]:
        starters.append(tuple(reflect_label_26(x) for x in r))
    assert len(starters) == 26

    # Check all 260 orbit differences across the 26 starters AND verify the REFLECTED.md W/X table
    within_seen = {}  # (layer, d in 1..5, z in 0..12) -> source_tag
    cross_seen = {}   # (d in 1..10, z in 0..12) -> source_tag

    def starter_tag(s_idx: int) -> str:
        if s_idx < 4:
            return "C"
        elif s_idx < 15:
            return chr(ord("a") + (s_idx - 4))
        else:
            return chr(ord("a") + (s_idx - 15))

    for s_idx, row in enumerate(starters):
        tag = starter_tag(s_idx)
        pts = [label_to_lij_26(x) for x in row]
        teams = [p[1] for p in pts]
        if len(set(teams)) != K:
            raise VerificationError(f"26^11 starter {s_idx}: repeated team in {row}")
        for a in range(K):
            l1, i1, j1 = pts[a]
            for b in range(a + 1, K):
                l2, i2, j2 = pts[b]
                if l1 == l2:
                    d = (i2 - i1) % 11
                    if d == 0:
                        raise VerificationError(f"26^11 starter {s_idx}: zero team diff")
                    if d <= 5:
                        z = (j2 - j1) % 13
                    else:
                        d = 11 - d
                        z = (j1 - j2) % 13
                    key = (l1, d, z)
                    if key in within_seen:
                        raise VerificationError(
                            f"26^11 duplicate within-layer diff {key} (starter {s_idx})"
                        )
                    within_seen[key] = tag
                else:
                    if l1 == 0 and l2 == 1:
                        d = (i2 - i1) % 11
                        z = (j2 - j1) % 13
                    else:
                        d = (i1 - i2) % 11
                        z = (j1 - j2) % 13
                    if d == 0:
                        raise VerificationError(f"26^11 starter {s_idx}: zero cross team diff")
                    key = (d, z)
                    if key in cross_seen:
                        raise VerificationError(
                            f"26^11 duplicate cross-layer diff {key} (starter {s_idx})"
                        )
                    cross_seen[key] = tag

    if len(within_seen) != 130 or len(cross_seen) != 130:
        raise VerificationError(
            f"26^11 difference count mismatch: within={len(within_seen)}, cross={len(cross_seen)}"
        )

    # Check exact agreement with the printed W/X table in REFLECTED.md
    for d in range(1, 6):
        exp_w, exp_x = EXPECTED_REFLECTED_WX[d]
        got_w = []
        got_x = []
        for z in range(13):
            t0 = within_seen[(0, d, z)]
            t1 = within_seen[(1, d, (-z) % 13)]
            if t0 != t1:
                raise VerificationError(
                    f"26^11 W table mismatch at d={d}, z={z}: layer0={t0}, layer1={t1}"
                )
            got_w.append(t0)

            tx_pos = cross_seen[(d, z)]
            tx_neg = cross_seen[(11 - d, z)]
            if tx_pos != tx_neg:
                raise VerificationError(
                    f"26^11 X table mismatch at d={d}, z={z}: +d={tx_pos}, -d={tx_neg}"
                )
            got_x.append(tx_pos)
        if "".join(got_w) != exp_w:
            raise VerificationError(
                f"26^11 W row d={d} mismatch: computed {''.join(got_w)!r} != REFLECTED.md {exp_w!r}"
            )
        if "".join(got_x) != exp_x:
            raise VerificationError(
                f"26^11 X row d={d} mismatch: computed {''.join(got_x)!r} != REFLECTED.md {exp_x!r}"
            )

    # Generate blocks in exact order specified in REFLECTED.md / LAB_NOTES:
    # for each of 26 starters, translations by (0, t, u) with t in 0..10 then u in 0..12,
    # each block sorted ascending.
    blocks: List[Tuple[int, ...]] = []
    for row in starters:
        pts = [label_to_lij_26(x) for x in row]
        for t in range(11):
            for u in range(13):
                blk = tuple(sorted(lij_to_label_26(l, i + t, j + u) for (l, i, j) in pts))
                blocks.append(blk)

    return blocks, {
        "starters": len(starters),
        "within_diffs": len(within_seen),
        "cross_diffs": len(cross_seen),
        "wx_table_verified": True,
    }


# ---------------------------------------------------------------------------
# 4. Independent regenerator & orbit certificate for 38^11 (BINARY.md)
# ---------------------------------------------------------------------------

EXPECTED_BINARY_D_TABLE = {
    1: [2, 6],
    2: [7, 10],
    3: [1, 4, 8, 11, 14, 15, 16, 23, 24, 28],
    4: [0, 5, 21, 25, 27, 31],
    5: [3, 9, 17, 20, 22, 26],
    6: [12, 13, 18, 19, 29, 30],
}

# Six-row fill base starters printed verbatim in BINARY.md
BINARY_FILL_BASE = [
    ((0, 0), (1, 10), (1, 3), (5, 8), (5, 7)),
    ((0, 0), (2, 4), (4, 10), (4, 5), (4, 1)),
    ((0, 0), (2, 2), (4, 7), (4, 6), (5, 3)),
]


def parse_38_seeds(raw: bytes) -> List[Tuple[int, ...]]:
    lines = read_strict_lf_lines(raw, "38.txt")
    if len(lines) != 6:
        raise VerificationError(f"38.txt: expected 6 rows, got {len(lines)}")
    rows: List[Tuple[int, ...]] = []
    for idx, line in enumerate(lines):
        row = parse_strict_int_line(line, K, allow_neg_one=(idx >= 3), ctx=f"38.txt:{idx+1}")
        for pos, val in enumerate(row):
            if idx < 3:
                if not (0 <= val < 352):
                    raise VerificationError(f"38.txt:{idx+1}: ordinary code {val} out of 0..351")
            else:
                if pos == 0:
                    if val != -1:
                        raise VerificationError(f"38.txt:{idx+1}: expected -1 placeholder at col 0")
                else:
                    if not (0 <= val < 352):
                        raise VerificationError(f"38.txt:{idx+1}: ordinary code {val} out of 0..351")
        rows.append(row)
    return rows


def rot_R(v: int) -> int:
    """Parity-extended cyclic left rotation on 4-bit integer v."""
    if not (0 <= v < 16):
        raise VerificationError(f"rot_R input out of range: {v}")
    parity = (v.bit_count()) & 1
    return ((v << 1) & 15) | parity


def decode_38_point(code: int, row_idx: int) -> Tuple[str, int, int, int]:
    """Decode a 38.txt token into ('O', t, p, v) or ('E', t, h, p)."""
    if code == -1:
        if row_idx < 3:
            raise VerificationError(f"38.txt row {row_idx+1}: unexpected -1")
        h = row_idx - 3
        return ("E", 0, h, 0)
    t = code // 32
    rem = code % 32
    p = rem // 16
    v = rem % 16
    return ("O", t, p, v)


def apply_S_pt(pt: Tuple[str, int, int, int]) -> Tuple[str, int, int, int]:
    kind, t, x, y = pt
    if kind == "O":
        return ("O", (4 * t) % 11, x, rot_R(y))
    else:
        return ("E", (4 * t) % 11, x, y)


def apply_S_row(row: Sequence[Tuple[str, int, int, int]]) -> Tuple[Tuple[str, int, int, int], ...]:
    return tuple(apply_S_pt(pt) for pt in row)


def translate_38_pt(pt: Tuple[str, int, int, int], a: int, b: int, c: int) -> Tuple[str, int, int, int]:
    kind, t, x, y = pt
    if kind == "O":
        return ("O", (t + a) % 11, x ^ b, y ^ c)
    else:
        return ("E", (t + a) % 11, x, y ^ b)


def point_38_to_label(pt: Tuple[str, int, int, int]) -> int:
    kind, t, x, y = pt
    if kind == "O":
        # (t, p, v) -> 11*(16p + v) + t
        return 11 * (16 * x + y) + t
    else:
        # [t, h, p] -> 11*(32 + 2h + p) + t
        return 11 * (32 + 2 * x + y) + t


def fill_row_team_to_label(local_row: int, team: int) -> int:
    if not (0 <= local_row < 6 and 0 <= team < 11):
        raise VerificationError(f"invalid fill point ({local_row}, {team})")
    return 11 * (32 + local_row) + team


def regenerate_38(seeds: Sequence[Tuple[int, ...]]) -> Tuple[List[Tuple[int, ...]], dict]:
    """Independently verify algebra, difference tables, fill, and regenerate all 7,942 blocks."""
    if len(seeds) != 6:
        raise VerificationError(f"38^11: expected 6 seed rows, got {len(seeds)}")

    # 1. Verify R is GF(2)-linear and R^5 = id
    for u in range(16):
        x = u
        for _ in range(5):
            x = rot_R(x)
        if x != u:
            raise VerificationError(f"R^5({u}) = {x} != {u}")
        for w in range(16):
            if rot_R(u ^ w) != (rot_R(u) ^ rot_R(w)):
                raise VerificationError(f"R not linear on ({u}, {w})")

    # 2. Decode the 6 seed rows
    decoded_seeds = [tuple(decode_38_point(code, idx) for code in row) for idx, row in enumerate(seeds)]

    # 3. Verify rows 1 & 2 are fixed as sets by S
    for idx in (0, 1):
        s_img = set(apply_S_row(decoded_seeds[idx]))
        if s_img != set(decoded_seeds[idx]):
            raise VerificationError(f"38^11 seed row {idx+1} is NOT fixed as a set by S")

    # 4. Verify the D-value table in BINARY.md
    # Choose k in 0..4 such that 4^k * d in {1, 10} mod 11
    k_for_d = {}
    for d in range(1, 6):
        ks = [k for k in range(5) if (pow(4, k, 11) * d) % 11 in (1, 10)]
        if len(ks) != 1:
            raise VerificationError(f"Non-unique k for d={d}: {ks}")
        k_for_d[d] = ks[0]

    def rot_R_pow(v: int, k: int) -> int:
        x = v
        for _ in range(k):
            x = rot_R(x)
        return x

    d_all_seen: Set[int] = set()
    for row_num, seed in enumerate(decoded_seeds, start=1):
        ord_pts = [pt for pt in seed if pt[0] == "O"]
        d_counts = {}
        for i in range(len(ord_pts)):
            _, t1, p1, v1 = ord_pts[i]
            for j in range(i + 1, len(ord_pts)):
                _, t2, p2, v2 = ord_pts[j]
                diff = (t2 - t1) % 11
                if diff == 0:
                    raise VerificationError(f"38^11 seed row {row_num}: teammate collision")
                d_abs = diff if diff <= 5 else 11 - diff
                k = k_for_d[d_abs]
                D = 16 * (p1 ^ p2) + rot_R_pow(v1 ^ v2, k)
                d_counts[D] = d_counts.get(D, 0) + 1
        exp_list = EXPECTED_BINARY_D_TABLE[row_num]
        if row_num in (1, 2):
            if sorted(d_counts.keys()) != exp_list or any(c != 5 for c in d_counts.values()):
                raise VerificationError(
                    f"38^11 D-table mismatch on row {row_num}: got {d_counts}, expected {exp_list} x5"
                )
        else:
            if sorted(d_counts.keys()) != exp_list or any(c != 1 for c in d_counts.values()):
                raise VerificationError(
                    f"38^11 D-table mismatch on row {row_num}: got {d_counts}, expected {exp_list} x1"
                )
        for D in exp_list:
            if D in d_all_seen:
                raise VerificationError(f"38^11 duplicate D={D} across seed rows")
            d_all_seen.add(D)

    if d_all_seen != set(range(32)):
        raise VerificationError(f"38^11 D-values do not partition 0..31: {sorted(d_all_seen)}")

    # 5. Build all 22 starters: rows 1, 2 once each, then S^0..S^4 on rows 3..6
    starters: List[Tuple[Tuple[str, int, int, int], ...]] = [
        decoded_seeds[0],
        decoded_seeds[1],
    ]
    for idx in range(2, 6):
        cur = decoded_seeds[idx]
        for _ in range(5):
            starters.append(cur)
            cur = apply_S_row(cur)
    assert len(starters) == 22

    # 6. Check all 160 ordinary and 60 mixed difference classes directly across the 22 starters
    ord_diffs: Set[Tuple[int, int, int]] = set()
    mix_diffs: Set[Tuple[int, int, int]] = set()
    for s_idx, st in enumerate(starters):
        teams = [pt[1] for pt in st]
        if len(set(teams)) != K:
            raise VerificationError(f"38^11 starter {s_idx}: repeated team")
        extra_cnt = sum(1 for pt in st if pt[0] == "E")
        if extra_cnt > 1:
            raise VerificationError(f"38^11 starter {s_idx}: {extra_cnt} extra points (>1)")
        for i in range(K):
            for j in range(i + 1, K):
                a, b = st[i], st[j]
                if a[0] == "O" and b[0] == "O":
                    d = (b[1] - a[1]) % 11
                    d_abs = d if d <= 5 else 11 - d
                    key = (d_abs, a[2] ^ b[2], a[3] ^ b[3])
                    if key in ord_diffs:
                        raise VerificationError(f"38^11 duplicate ordinary diff {key}")
                    ord_diffs.add(key)
                else:
                    ex, od = (a, b) if a[0] == "E" else (b, a)
                    # ex = ('E', t_e, h, p_e), od = ('O', t_o, p_o, v_o)
                    dt = (od[1] - ex[1]) % 11
                    if dt == 0:
                        raise VerificationError(f"38^11 zero mixed team diff")
                    key = (ex[2], dt, od[2] ^ ex[3])
                    if key in mix_diffs:
                        raise VerificationError(f"38^11 duplicate mixed diff {key}")
                    mix_diffs.add(key)

    if len(ord_diffs) != 160:
        raise VerificationError(f"38^11 ordinary diffs count {len(ord_diffs)} != 160")
    if len(mix_diffs) != 60:
        raise VerificationError(f"38^11 mixed diffs count {len(mix_diffs)} != 60")

    # 7. Generate the 22 * 352 = 7,744 main blocks in exact order (a, b, c with c fastest)
    blocks: List[Tuple[int, ...]] = []
    for st in starters:
        for a in range(11):
            for b in range(2):
                for c in range(16):
                    blk = tuple(sorted(point_38_to_label(translate_38_pt(pt, a, b, c)) for pt in st))
                    blocks.append(blk)

    # 8. Build the 6-row fill (18 starters -> 198 blocks) from BINARY.md verbatim
    fill_starters: List[Tuple[Tuple[int, int], ...]] = []
    for m in (2, 4, 10):
        fill_starters.append(tuple((i, (m * pow(4, i, 11)) % 11) for i in range(5)))
    for base in BINARY_FILL_BASE:
        cur = base
        for _ in range(5):
            fill_starters.append(cur)
            cur = tuple(((i + 1) % 5 if i < 5 else 5, (4 * t) % 11) for (i, t) in cur)
    assert len(fill_starters) == 18

    # Verify all 30 within-row and 150 between-row differences of the 6-row fill
    fill_same: Set[Tuple[int, int]] = set()
    fill_between: Set[Tuple[int, int, int]] = set()
    for f_idx, fst in enumerate(fill_starters):
        if len(set(t for (_, t) in fst)) != K:
            raise VerificationError(f"38^11 fill starter {f_idx}: repeated team")
        for i in range(K):
            r1, t1 = fst[i]
            for j in range(i + 1, K):
                r2, t2 = fst[j]
                if r1 == r2:
                    d = (t2 - t1) % 11
                    d_abs = d if d <= 5 else 11 - d
                    key = (r1, d_abs)
                    if key in fill_same:
                        raise VerificationError(f"38^11 fill duplicate same-row diff {key}")
                    fill_same.add(key)
                else:
                    if r1 < r2:
                        key = (r1, r2, (t2 - t1) % 11)
                    else:
                        key = (r2, r1, (t1 - t2) % 11)
                    if key in fill_between:
                        raise VerificationError(f"38^11 fill duplicate between-row diff {key}")
                    fill_between.add(key)

    if len(fill_same) != 30 or len(fill_between) != 150:
        raise VerificationError(
            f"38^11 fill diff count mismatch: same={len(fill_same)}, between={len(fill_between)}"
        )

    # Expand the 18 fill starters by team shifts a in 0..10
    for fst in fill_starters:
        for a in range(11):
            blk = tuple(sorted(fill_row_team_to_label(r, (t + a) % 11) for (r, t) in fst))
            blocks.append(blk)

    assert len(blocks) == 7942
    return blocks, {
        "main_starters": len(starters),
        "fill_starters": len(fill_starters),
        "ordinary_diffs": len(ord_diffs),
        "mixed_diffs": len(mix_diffs),
        "fill_same_diffs": len(fill_same),
        "fill_between_diffs": len(fill_between),
        "d_table_verified": True,
    }


# ---------------------------------------------------------------------------
# 5. Negative-control suite (must reject 100% of damaged / malformed inputs)
# ---------------------------------------------------------------------------

def expect_rejected(label: str, fn) -> None:
    try:
        fn()
    except VerificationError:
        return
    raise AssertionError(f"NEGATIVE CONTROL FAILED (accepted damaged input): {label}")


def run_negative_controls(
    raw_26_seeds: bytes,
    raw_38_seeds: bytes,
    blocks_26: List[Tuple[int, ...]],
    raw_blocks_26: bytes,
    blocks_38: List[Tuple[int, ...]],
    raw_blocks_38: bytes,
) -> int:
    count = 0

    def check_reject(desc: str, fn) -> None:
        nonlocal count
        expect_rejected(desc, fn)
        count += 1

    # --- A. Strict parser negative controls on seed files ---
    check_reject("26.txt CRLF", lambda: parse_26_seeds(raw_26_seeds.replace(b"\n", b"\r\n")))
    check_reject("26.txt missing trailing LF", lambda: parse_26_seeds(raw_26_seeds[:-1]))
    check_reject("26.txt trailing space", lambda: parse_26_seeds(raw_26_seeds.replace(b"\n", b" \n", 1)))
    check_reject("26.txt double space", lambda: parse_26_seeds(raw_26_seeds.replace(b" ", b"  ", 1)))
    check_reject("26.txt tab char", lambda: parse_26_seeds(raw_26_seeds.replace(b" ", b"\t", 1)))
    check_reject("26.txt dropped row", lambda: parse_26_seeds(b"\n".join(raw_26_seeds.splitlines()[:-1]) + b"\n"))
    check_reject("26.txt extra row", lambda: parse_26_seeds(raw_26_seeds + raw_26_seeds.splitlines()[0] + b"\n"))
    check_reject("26.txt leading zero", lambda: parse_26_seeds(raw_26_seeds.replace(b" 2 ", b" 02 ", 1)))
    check_reject("26.txt out-of-range 286", lambda: parse_26_seeds(raw_26_seeds.replace(b"285", b"286", 1)))
    check_reject("26.txt negative label", lambda: parse_26_seeds(raw_26_seeds.replace(b"78 ", b"-1 ", 1)))
    check_reject("26.txt empty", lambda: parse_26_seeds(b""))

    check_reject("38.txt CRLF", lambda: parse_38_seeds(raw_38_seeds.replace(b"\n", b"\r\n")))
    check_reject("38.txt missing trailing LF", lambda: parse_38_seeds(raw_38_seeds[:-1]))
    check_reject("38.txt trailing space", lambda: parse_38_seeds(raw_38_seeds.replace(b"\n", b" \n", 1)))
    check_reject("38.txt double space", lambda: parse_38_seeds(raw_38_seeds.replace(b" ", b"  ", 1)))
    check_reject("38.txt dropped row", lambda: parse_38_seeds(b"\n".join(raw_38_seeds.splitlines()[:-1]) + b"\n"))
    check_reject("38.txt extra row", lambda: parse_38_seeds(raw_38_seeds + raw_38_seeds.splitlines()[0] + b"\n"))
    check_reject("38.txt -1 in ordinary row", lambda: parse_38_seeds(raw_38_seeds.replace(b"46 ", b"-1 ", 1)))
    check_reject("38.txt non -1 in mixed col 0", lambda: parse_38_seeds(raw_38_seeds.replace(b"-1 ", b"0 ", 1)))
    check_reject("38.txt out-of-range 352", lambda: parse_38_seeds(raw_38_seeds.replace(b"344", b"352", 1)))
    check_reject("38.txt -2 token", lambda: parse_38_seeds(raw_38_seeds.replace(b"-1 ", b"-2 ", 1)))

    # --- B. Corrupted seed arithmetic controls ---
    seeds_26 = parse_26_seeds(raw_26_seeds)
    for idx in range(15):
        mut = list(seeds_26)
        r = list(mut[idx])
        r[-1] = (r[-1] + 1) % 286
        mut[idx] = tuple(r)
        check_reject(f"26.txt perturbed row {idx+1}", lambda m=mut: regenerate_26(m))

    seeds_38 = parse_38_seeds(raw_38_seeds)
    for idx in range(6):
        mut = list(seeds_38)
        r = list(mut[idx])
        r[-1] = (r[-1] + 1) % 352
        mut[idx] = tuple(r)
        check_reject(f"38.txt perturbed row {idx+1}", lambda m=mut: regenerate_38(m))

    # --- C. Expanded blocks file strict parser + combinatorial damage controls ---
    for g, blks, raw_blks in ((26, blocks_26, raw_blocks_26), (38, blocks_38, raw_blocks_38)):
        n = U * g
        check_reject(f"blocks{g} CRLF", lambda rb=raw_blks, g=g: parse_blocks_file_bytes(rb.replace(b"\n", b"\r\n"), g, f"blocks{g}"))
        check_reject(f"blocks{g} missing final LF", lambda rb=raw_blks, g=g: parse_blocks_file_bytes(rb[:-1], g, f"blocks{g}"))
        check_reject(f"blocks{g} trailing space", lambda rb=raw_blks, g=g: parse_blocks_file_bytes(rb.replace(b"\n", b" \n", 1), g, f"blocks{g}"))
        check_reject(f"blocks{g} leading space", lambda rb=raw_blks, g=g: parse_blocks_file_bytes(b" " + rb, g, f"blocks{g}"))
        check_reject(f"blocks{g} double space", lambda rb=raw_blks, g=g: parse_blocks_file_bytes(rb.replace(b" ", b"  ", 1), g, f"blocks{g}"))
        check_reject(f"blocks{g} non-ASCII", lambda rb=raw_blks, g=g: parse_blocks_file_bytes(b"\xff" + rb[1:], g, f"blocks{g}"))
        check_reject(f"blocks{g} omitted block", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, b[:-1]))
        check_reject(f"blocks{g} extra block", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, list(b) + [b[0]]))
        check_reject(f"blocks{g} duplicated block replacing last", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, list(b[:-1]) + [b[0]]))
        check_reject(f"blocks{g} unsorted block", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, [(b[0][1], b[0][0], b[0][2], b[0][3], b[0][4])] + list(b[1:])))
        check_reject(f"blocks{g} short block (4-set)", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, [b[0][:4]] + list(b[1:])))
        check_reject(f"blocks{g} long block (6-set)", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, [b[0] + (n - 1,)] + list(b[1:])))
        check_reject(f"blocks{g} out-of-range point", lambda b=blks, g=g, n=n: verify_5gdd_blocks_strict(g, [b[0][:4] + (n,)] + list(b[1:])))
        check_reject(f"blocks{g} negative point", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, [(-1,) + b[0][1:]] + list(b[1:])))
        check_reject(f"blocks{g} duplicate point inside block", lambda b=blks, g=g: verify_5gdd_blocks_strict(g, [(b[0][0], b[0][0], b[0][2], b[0][3], b[0][4])] + list(b[1:])))

        # Teammate collision inside a single block
        b0 = list(blks[0])
        t0 = b0[0] % U
        teammate_of_0 = (b0[0] + U) % n
        b_coll = tuple(sorted([b0[0], teammate_of_0, b0[2], b0[3], b0[4]]))
        check_reject(f"blocks{g} teammate collision", lambda b=blks, bc=b_coll, g=g: verify_5gdd_blocks_strict(g, [bc] + list(b[1:])))

        # Multiple replication-preserving teammate swaps across distinct blocks
        swaps_done = 0
        for b_idx in range(1, len(blks)):
            # Find a block containing a teammate of blks[0][0] (same mod 11, different value)
            x0 = blks[0][0]
            mates = [y for y in blks[b_idx] if y % U == x0 % U and y != x0]
            if not mates:
                continue
            y0 = mates[0]
            new_b0 = tuple(sorted(y0 if v == x0 else v for v in blks[0]))
            new_bi = tuple(sorted(x0 if v == y0 else v for v in blks[b_idx]))
            mut = list(blks)
            mut[0] = new_b0
            mut[b_idx] = new_bi
            # Verify replication is genuinely preserved by this mutation!
            assert len(set(v % U for v in new_b0)) == K and len(set(v % U for v in new_bi)) == K
            check_reject(
                f"blocks{g} rep-preserving teammate swap #{swaps_done+1} (blocks 0,{b_idx})",
                lambda m=mut, g=g: verify_5gdd_blocks_strict(g, m),
            )
            swaps_done += 1
            if swaps_done >= 10:
                break
        assert swaps_done == 10

        # Single-entry perturbation in 10 spread-out blocks
        step = len(blks) // 10
        for s in range(10):
            idx = s * step
            row = list(blks[idx])
            row[0] = (row[0] + U) % n  # replace with teammate -> keeps team set valid!
            mut = list(blks)
            mut[idx] = tuple(sorted(row))
            check_reject(
                f"blocks{g} single-point teammate shift at block {idx}",
                lambda m=mut, g=g: verify_5gdd_blocks_strict(g, m),
            )

    return count


# ---------------------------------------------------------------------------
# 6. Cross-checks against REFLECTED.md, BINARY.md, and GeminiVerify26_38.lean
# ---------------------------------------------------------------------------

def cross_check_prose_docs(
    root: Path,
    seeds_26: Sequence[Tuple[int, ...]],
    seeds_38: Sequence[Tuple[int, ...]],
) -> None:
    """Verify numerical claims & tables printed in REFLECTED.md and BINARY.md."""
    # Check REFLECTED.md row-5 example: single layer-0 point (0,0,0), four layer-1 (i,j)
    # equal to (8,3), (10,4), (1,9), (4,11) -> X at (3,3), (1,4), (1,9), (4,11).
    row5_pts = [label_to_lij_26(x) for x in seeds_26[4]]
    l0 = [p for p in row5_pts if p[0] == 0]
    l1 = [(p[1], p[2]) for p in row5_pts if p[0] == 1]
    if l0 != [(0, 0, 0)] or sorted(l1) != sorted([(8, 3), (10, 4), (1, 9), (4, 11)]):
        raise VerificationError(f"REFLECTED.md row 5 example mismatch: l0={l0}, l1={l1}")

    # Check BINARY.md printed 38.txt table matches 38.txt verbatim
    bin_md = (root / "BINARY.md").read_bytes()
    if b"\r" in bin_md:
        raise VerificationError("BINARY.md contains CR")
    bin_txt = bin_md.decode("utf-8")
    seed_block_text = "\n".join(" ".join(str(x) for x in r) for r in seeds_38)
    if seed_block_text not in bin_txt:
        raise VerificationError("BINARY.md does not contain 38.txt rows verbatim")

    # Check BINARY.md mixed-seed quadratic-residue claim:
    # In each mixed seed (rows 4,5,6) and for each bit p in {0,1},
    # the two ordinary team values are one each from {1,4,5,9,3} and its negative {10,7,6,2,8} mod 11.
    qr = {1, 4, 5, 9, 3}
    nqr = {10, 7, 6, 2, 8}
    for r_idx in (3, 4, 5):
        pts = [decode_38_point(code, r_idx) for code in seeds_38[r_idx]]
        for p_bit in (0, 1):
            ts = [pt[1] for pt in pts if pt[0] == "O" and pt[2] == p_bit]
            if len(ts) != 2 or not ((ts[0] in qr and ts[1] in nqr) or (ts[1] in qr and ts[0] in nqr)):
                raise VerificationError(
                    f"BINARY.md mixed-seed QR/NQR claim failed on row {r_idx+1} p={p_bit}: {ts}"
                )

    ref_md = (root / "REFLECTED.md").read_bytes()
    if b"\r" in ref_md:
        raise VerificationError("REFLECTED.md contains CR")


def cross_check_lean_file(
    lean_path: Path,
    seeds_26: Sequence[Tuple[int, ...]],
    seeds_38: Sequence[Tuple[int, ...]],
) -> bool:
    """Confirm that GeminiVerify26_38.lean embeds exact 26.txt, 38.txt, fillBase38, and is pure-kernel."""
    if not lean_path.exists():
        return False
    raw = lean_path.read_bytes()
    text = raw.decode("utf-8")
    for forbidden in ("native_decide", "ofReduceBool", "sorry", "axiom "):
        # Ignore comments
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        if forbidden in code_only:
            raise VerificationError(f"GeminiVerify26_38.lean contains forbidden token {forbidden!r}")

    def extract_def_ints(name: str) -> List[int]:
        m = re.search(rf"def\s+{name}\b[^\n]*:=\s*\[(.*?)\n\]", text, re.S)
        if not m:
            raise VerificationError(f"GeminiVerify26_38.lean: missing {name} block")
        return [int(x) for x in re.findall(r"-?\d+", m.group(1))]

    if extract_def_ints("seeds26") != [x for r in seeds_26 for x in r]:
        raise VerificationError("GeminiVerify26_38.lean: seeds26 does not match 26.txt")
    if extract_def_ints("seeds38") != [x for r in seeds_38 for x in r]:
        raise VerificationError("GeminiVerify26_38.lean: seeds38 does not match 38.txt")
    exp_fill = [v for row in BINARY_FILL_BASE for pair in row for v in pair]
    if extract_def_ints("fillBase38") != exp_fill:
        raise VerificationError("GeminiVerify26_38.lean: fillBase38 does not match BINARY.md")
    return True


def main() -> int:
    root = Path(__file__).resolve().parent

    # --- 26^11 ---
    raw_26 = (root / "26.txt").read_bytes()
    seeds_26 = parse_26_seeds(raw_26)
    regen_26, info_26 = regenerate_26(seeds_26)
    stats_26 = verify_5gdd_blocks_strict(26, regen_26, require_sorted_block=True)
    regen_26_bytes = format_blocks_bytes(regen_26)
    sha_26 = hashlib.sha256(regen_26_bytes).hexdigest()

    disk_26_path = root / "blocks26.txt"
    if not disk_26_path.exists():
        raise VerificationError("blocks26.txt not found on disk")
    raw_disk_26 = disk_26_path.read_bytes()
    disk_26_blocks = parse_blocks_file_bytes(raw_disk_26, 26, "blocks26.txt")
    verify_5gdd_blocks_strict(26, disk_26_blocks, require_sorted_block=True)
    if raw_disk_26 != regen_26_bytes:
        raise VerificationError("blocks26.txt does NOT match independently regenerated bytes")
    print(f"[PASS] 26^11: {stats_26} | orbit={info_26} | sha256={sha_26}")

    # --- 38^11 ---
    raw_38 = (root / "38.txt").read_bytes()
    seeds_38 = parse_38_seeds(raw_38)
    regen_38, info_38 = regenerate_38(seeds_38)
    stats_38 = verify_5gdd_blocks_strict(38, regen_38, require_sorted_block=True)
    regen_38_bytes = format_blocks_bytes(regen_38)
    sha_38 = hashlib.sha256(regen_38_bytes).hexdigest()

    disk_38_path = root / "blocks38.txt"
    if not disk_38_path.exists():
        raise VerificationError("blocks38.txt not found on disk")
    raw_disk_38 = disk_38_path.read_bytes()
    disk_38_blocks = parse_blocks_file_bytes(raw_disk_38, 38, "blocks38.txt")
    verify_5gdd_blocks_strict(38, disk_38_blocks, require_sorted_block=True)
    if raw_disk_38 != regen_38_bytes:
        raise VerificationError("blocks38.txt does NOT match independently regenerated bytes")
    print(f"[PASS] 38^11: {stats_38} | orbit={info_38} | sha256={sha_38}")

    # --- Negative controls ---
    neg_count = run_negative_controls(
        raw_26, raw_38, regen_26, regen_26_bytes, regen_38, regen_38_bytes
    )
    print(f"[PASS] Negative controls: {neg_count}/{neg_count} damaged/malformed inputs rejected")

    # --- Prose & Lean cross-checks ---
    cross_check_prose_docs(root, seeds_26, seeds_38)
    print("[PASS] Prose checks: REFLECTED.md & BINARY.md numerical tables/claims & LF endings verified")

    lean_file = root / "GeminiVerify26_38.lean"
    if cross_check_lean_file(lean_file, seeds_26, seeds_38):
        print("[PASS] GeminiVerify26_38.lean embedded seeds26/seeds38/fillBase38 match disk & pure-kernel verified")

    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (VerificationError, AssertionError) as err:
        print(f"[FAIL] {err}", file=sys.stderr)
        sys.exit(1)
