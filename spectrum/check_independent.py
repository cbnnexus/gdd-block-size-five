"""Independent end-to-end checker for the uniform 5-GDD spectrum theorem (u >= 6).

Written from scratch from the mathematical definition and live primary sources,
without importing verify.py, sources.py, or audit.py.

Usage:
  python -B check_independent.py PINNED_REPO ZENODO_DIR JOURNAL_PDF ARXIV_HTML [REPLAY_DIR FIRST_LOG SECOND_LOG]
"""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
import zipfile
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import fitz  # PyMuPDF

HERE = Path(__file__).resolve().parent
PINNED_REV = "6affd10dad834739868ca17fa30d08715e0c51a8"
PINNED_T215_TREE = "0694933690554ebc5cc9e6c44a63b2a7d9519f14"
PROFILES_LF_SHA256 = "337e3f2aff8ebb38a478d20e76b52194a39ada38d262c88d1574ef8fcb2f8329"


class CheckError(Exception):
    pass


def necessary_conditions(g: int, u: int) -> Tuple[bool, int, int]:
    """Return (admissible, degree_r, blocks_b) for uniform 5-GDD of type g^u."""
    if g < 1 or u < 5:
        return (False, 0, 0)
    num_r = g * (u - 1)
    num_b = g * g * u * (u - 1)
    ok = (num_r % 4 == 0) and (num_b % 20 == 0)
    return (ok, num_r // 4 if ok else -1, num_b // 20 if ok else -1)


def bareiss_det(matrix: List[List[int]]) -> int:
    """Exact integer determinant via fraction-free Bareiss algorithm."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    prev_pivot = 1
    sign = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap_row = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if swap_row is None:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                if num % prev_pivot != 0:
                    raise CheckError("Bareiss exact division failed")
                a[i][j] = num // prev_pivot
        prev_pivot = pivot
    return sign * a[n - 1][n - 1]


def verify_2_11_nonexistence() -> None:
    """Verify the square incidence matrix Gram determinant obstruction for 2^11."""
    ok, r, b = necessary_conditions(2, 11)
    if not (ok and r == 5 and b == 22):
        raise CheckError(f"Unexpected parameters for 2^11: {(ok, r, b)}")
    A = [
        [5 if i == j else (0 if (i // 2) == (j // 2) else 1) for j in range(22)]
        for i in range(22)
    ]
    det = bareiss_det(A)
    expected = (5 ** 13) * (3 ** 10)
    if det != expected:
        raise CheckError(f"2^11 Gram det mismatch: got {det}, expected {expected}")
    tmp, v5 = det, 0
    while tmp % 5 == 0:
        tmp //= 5
        v5 += 1
    if v5 != 13 or (v5 % 2 == 0):
        raise CheckError(f"Unexpected 5-adic valuation for 2^11 det: {v5}")
    print(f"[OK] 2^11 Gram matrix exact det = {det} = 5^13 * 3^10 (v_5 = 13, odd)")


def parse_set_or_int(expr: str) -> List[int]:
    expr = expr.strip()
    if expr.startswith("{") and expr.endswith("}"):
        return [int(p.strip()) for p in expr[1:-1].split(",") if p.strip()]
    return [int(expr)]


def parse_forbes_ajc_pdf(pdf_path: Path) -> Tuple[Set[Tuple[int, int]], Set[Tuple[int, int]]]:
    doc = fitz.open(str(pdf_path))
    p2_spans = [
        sp
        for blk in doc[1].get_text("dict")["blocks"]
        if blk.get("type") == 0
        for line in blk["lines"]
        for sp in line["spans"]
    ]
    joined = ""
    span_offsets: List[Tuple[int, int, int]] = []
    for idx, sp in enumerate(p2_spans):
        s_start = len(joined)
        joined += sp["text"]
        span_offsets.append((s_start, len(joined), idx))

    m_t12 = re.search(r"Theorem\s+1\.2", joined)
    if not m_t12:
        raise CheckError("Could not find 'Theorem 1.2' in AJC PDF page 2")
    m_ex = re.search(r"except\s+for\s+types", joined[m_t12.start():])
    m_poss = re.search(r"and\s+except\s+possibly", joined[m_t12.start():])
    if not m_ex or not m_poss:
        raise CheckError("Could not locate fixed-exclusion clause in AJC PDF")
    ex_start = m_t12.start() + m_ex.end()
    ex_end = m_t12.start() + m_poss.start()

    fixed_spans = [
        p2_spans[idx] for s0, s1, idx in span_offsets if s1 > ex_start and s0 < ex_end
    ]
    fixed: Set[Tuple[int, int]] = set()
    i = 0
    while i < len(fixed_spans):
        m_base = re.fullmatch(r"\s*(\d+)\s*", fixed_spans[i]["text"])
        if m_base and i + 1 < len(fixed_spans):
            nxt = fixed_spans[i + 1]
            m_exp = re.fullmatch(r"\s*(\d+)\s*", nxt["text"])
            if (
                m_exp
                and nxt["size"] < fixed_spans[i]["size"] * 0.85
                and nxt["origin"][1] < fixed_spans[i]["origin"][1] - 1.5
            ):
                fixed.add((int(m_base.group(1)), int(m_exp.group(1))))
                i += 2
                continue
        i += 1

    p3_lines: List[str] = []
    done_p3 = False
    for blk in doc[2].get_text("dict")["blocks"]:
        if blk.get("type") != 0:
            continue
        for line in blk["lines"]:
            text = "".join(sp["text"] for sp in line["spans"]).strip()
            if text.startswith("A.D. FORBES") or text == "3":
                continue
            if text:
                p3_lines.append(text)
                if text.endswith("."):
                    done_p3 = True
                    break
        if done_p3:
            break
    if not done_p3:
        raise CheckError("Did not find terminating period for Theorem 1.2 on page 3")

    possible: List[Tuple[int, int]] = []
    pat = re.compile(r"^g\s*(?:=|∈)\s*(\{[^}]+\}|\d+)\s+and\s+u\s*(?:=|∈)\s*(\{[^}]+\}|\d+)\s*[;.]$")
    for line in p3_lines:
        m = pat.match(line)
        if not m:
            raise CheckError(f"Unparsed Theorem 1.2 line in AJC PDF: {line!r}")
        for g in parse_set_or_int(m.group(1)):
            for u in parse_set_or_int(m.group(2)):
                possible.append((g, u))

    if len(possible) != len(set(possible)):
        raise CheckError("Duplicate (g, u) pair in AJC PDF")
    doc.close()
    return fixed, set(possible)


def parse_forbes_arxiv_html(html_path: Path) -> Tuple[Set[Tuple[int, int]], Set[Tuple[int, int]]]:
    html = html_path.read_text(encoding="utf-8")
    start = html.find('id="S1.Thmtheorem2"')
    if start == -1:
        raise CheckError("Could not find S1.Thmtheorem2 in arXiv HTML")
    end = html.find('id="S2"', start)
    if end == -1:
        raise CheckError("Could not find S2 after Theorem 1.2 in arXiv HTML")
    block = html[start:end]
    alt_block = re.sub(
        r'<math[^>]*alttext="([^"]+)"[^>]*>.*?</math>',
        lambda m: f" [[{m.group(1)}]] ",
        block,
        flags=re.S,
    )
    plain = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", alt_block))

    m_fixed = re.search(r"except for types(.*?)and except possibly for:", plain)
    if not m_fixed:
        raise CheckError("Could not locate fixed exclusions in arXiv HTML")
    fixed = {(int(g), int(u)) for g, u in re.findall(r"\[\[(\d+)\^\{(\d+)\}\]\]", m_fixed.group(1))}

    m_poss = re.search(r"and except possibly for:(.*)$", plain)
    if not m_poss:
        raise CheckError("Could not locate possible exceptions in arXiv HTML")
    clause_pat = re.compile(
        r"\[\[g\s*(?:=|\\in)\s*(\\\{[^}]+\}|\{[^}]+\}|\d+)\]\]\s*and\s*\[\[u\s*(?:=|\\in)\s*(\\\{[^}]+\}|\{[^}]+\}|\d+)\]\]"
    )
    clauses = clause_pat.findall(m_poss.group(1))
    if len(clauses) != 7:
        raise CheckError(f"Expected 7 clauses in arXiv HTML, got {len(clauses)}")
    possible: List[Tuple[int, int]] = []
    for g_str, u_str in clauses:
        gs = parse_set_or_int(g_str.replace("\\{", "{").replace("\\}", "}"))
        us = parse_set_or_int(u_str.replace("\\{", "{").replace("\\}", "}"))
        for g in gs:
            for u in us:
                possible.append((g, u))
    if len(possible) != len(set(possible)):
        raise CheckError("Duplicate (g, u) pair in arXiv HTML")
    return fixed, set(possible)


CANON_LINE_RE = re.compile(rb"^(0|[1-9][0-9]*) (0|[1-9][0-9]*) (0|[1-9][0-9]*) (0|[1-9][0-9]*) (0|[1-9][0-9]*)$")


def parse_blocks_strict(raw: bytes, g: int, u: int) -> List[Tuple[int, int, int, int, int]]:
    if not raw:
        raise CheckError("Empty blocks file")
    if b"\r\n" in raw:
        stripped = raw.replace(b"\r\n", b"")
        if b"\r" in stripped or b"\n" in stripped:
            raise CheckError("Mixed line endings")
        sep = b"\r\n"
    else:
        if b"\r" in raw:
            raise CheckError("Bare CR line ending")
        sep = b"\n"
    if not raw.endswith(sep):
        raise CheckError("Missing trailing newline")
    lines = raw[:-len(sep)].split(sep)
    v = g * u
    blocks: List[Tuple[int, int, int, int, int]] = []
    for idx, line in enumerate(lines, start=1):
        m = CANON_LINE_RE.match(line)
        if not m:
            raise CheckError(f"Malformed line {idx}: {line[:60]!r}")
        pts = tuple(int(x) for x in m.groups())
        if not (0 <= pts[0] < pts[1] < pts[2] < pts[3] < pts[4] < v):
            raise CheckError(f"Line {idx}: invalid/unsorted labels {pts}")
        blocks.append(pts)
    return blocks


def verify_gdd_blocks(g: int, u: int, blocks: Sequence[Tuple[int, int, int, int, int]]) -> Tuple[int, int]:
    ok, exp_r, exp_b = necessary_conditions(g, u)
    if not ok:
        raise CheckError(f"Type {g}^{u} fails necessary conditions")
    if len(blocks) != exp_b:
        raise CheckError(f"Type {g}^{u}: expected {exp_b} blocks, got {len(blocks)}")

    v = g * u
    deg = [0] * v
    pair_counts = bytearray(v * (v - 1) // 2)
    row_offsets = [x * (2 * v - x - 1) // 2 - x - 1 for x in range(v)]

    for b_idx, blk in enumerate(blocks):
        a, b, c, d, e = blk
        if not (0 <= a < b < c < d < e < v):
            raise CheckError(f"Block {b_idx} invalid: {blk}")
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
        deg[d] += 1
        deg[e] += 1
        for x, y in ((a, b), (a, c), (a, d), (a, e), (b, c), (b, d), (b, e), (c, d), (c, e), (d, e)):
            pos = row_offsets[x] + y
            if pair_counts[pos] != 0:
                raise CheckError(f"Type {g}^{u}: repeated pair ({x}, {y})")
            pair_counts[pos] = 1

    for p, d_val in enumerate(deg):
        if d_val != exp_r:
            raise CheckError(f"Type {g}^{u}: point {p} has degree {d_val} != {exp_r}")

    team = [-1] * v
    team_id = 0
    for p in range(v):
        if team[p] != -1:
            continue
        members = [p]
        for q in range(p):
            if pair_counts[row_offsets[q] + p] == 0:
                members.append(q)
        off_p = row_offsets[p]
        for q in range(p + 1, v):
            if pair_counts[off_p + q] == 0:
                members.append(q)
        if len(members) != g:
            raise CheckError(f"Type {g}^{u}: non-meeting component size {len(members)} != {g}")
        for m in members:
            if team[m] != -1:
                raise CheckError(f"Type {g}^{u}: overlapping non-meeting component")
            team[m] = team_id
        team_id += 1

    if team_id != u:
        raise CheckError(f"Type {g}^{u}: reconstructed {team_id} teams != {u}")

    cross_pairs = 0
    for x in range(v):
        tx = team[x]
        off_x = row_offsets[x]
        for y in range(x + 1, v):
            cnt = pair_counts[off_x + y]
            if team[y] == tx:
                if cnt != 0:
                    raise CheckError(f"Type {g}^{u}: within-team pair ({x}, {y}) covered")
            else:
                if cnt != 1:
                    raise CheckError(f"Type {g}^{u}: cross-team pair ({x}, {y}) count {cnt}")
                cross_pairs += 1

    if cross_pairs != 10 * exp_b:
        raise CheckError(f"Type {g}^{u}: cross_pairs mismatch")
    return (exp_b, cross_pairs)


def load_manifest(manifest_path: Path) -> List[Dict[str, str]]:
    lines = manifest_path.read_text(encoding="ascii").splitlines()
    if not lines or lines[0] != "g\tu\tpath\tmember\tsha256_file\tsha256_blocks":
        raise CheckError("Unexpected manifest header")
    rows = []
    seen: Set[Tuple[int, int]] = set()
    for idx, line in enumerate(lines[1:], start=2):
        parts = line.split("\t")
        if len(parts) != 6:
            raise CheckError(f"Manifest line {idx}: expected 6 fields")
        key = (int(parts[0]), int(parts[1]))
        if key in seen:
            raise CheckError(f"Duplicate manifest key {key}")
        seen.add(key)
        rows.append(dict(zip(("g", "u", "path", "member", "sha256_file", "sha256_blocks"), parts)))
    return rows


def read_witness_bytes(row: Dict[str, str], git_root: Path, zen_root: Path) -> bytes:
    rel = row["path"]
    fpath = (zen_root if rel[0].isdigit() else git_root) / rel
    if not fpath.is_file():
        raise CheckError(f"Missing witness file: {fpath}")
    file_bytes = fpath.read_bytes()
    if hashlib.sha256(file_bytes).hexdigest() != row["sha256_file"]:
        raise CheckError(f"File SHA-256 mismatch for {rel}")
    member = row["member"]
    if member == "-":
        if row["sha256_blocks"] != row["sha256_file"]:
            raise CheckError(f"Plain file hash fields disagree for {rel}")
        return file_bytes
    with zipfile.ZipFile(fpath, "r") as zf:
        if zf.namelist().count(member) != 1:
            raise CheckError(f"Ambiguous or missing ZIP member {member} in {rel}")
        block_bytes = zf.read(member)
    if hashlib.sha256(block_bytes).hexdigest() != row["sha256_blocks"]:
        raise CheckError(f"Member SHA-256 mismatch for {rel}:{member}")
    return block_bytes


def expect_reject(label: str, fn) -> None:
    try:
        fn()
    except CheckError:
        return
    raise AssertionError(f"NEGATIVE CONTROL ACCEPTED: {label}")


def run_negative_controls(
    rows: List[Dict[str, str]],
    parsed_by_key: Dict[Tuple[int, int], Tuple[bytes, List[Tuple[int, int, int, int, int]]]],
    expected_positive: Set[Tuple[int, int]],
    git_root: Path,
    zen_root: Path,
) -> None:
    keys_list = [(int(r["g"]), int(r["u"])) for r in rows]

    def check_key_set(ks: List[Tuple[int, int]]) -> None:
        if len(ks) != len(set(ks)) or set(ks) != expected_positive:
            raise CheckError("Invalid key set")

    expect_reject("missing key", lambda: check_key_set(keys_list[:-1]))
    expect_reject("duplicate key", lambda: check_key_set(keys_list + [keys_list[0]]))
    expect_reject("swapped key", lambda: check_key_set([(keys_list[0][1], keys_list[0][0])] + keys_list[1:]))
    expect_reject("extra (10,5)", lambda: check_key_set(keys_list + [(10, 5)]))

    cnt = 4
    for row in rows:
        g, u = int(row["g"]), int(row["u"])
        raw, blocks = parsed_by_key[(g, u)]

        bad_row = dict(row)
        bad_row["sha256_file"] = ("0" if row["sha256_file"][0] != "0" else "1") + row["sha256_file"][1:]
        expect_reject(f"{g}^{u} bad sha256", lambda r=bad_row: read_witness_bytes(r, git_root, zen_root))
        expect_reject(f"{g}^{u} swapped (u,g)", lambda b=blocks, g=g, u=u: verify_gdd_blocks(u, g, b))
        expect_reject(f"{g}^{u} truncated", lambda b=blocks, g=g, u=u: verify_gdd_blocks(g, u, b[:-1]))
        expect_reject(f"{g}^{u} extra block", lambda b=blocks, g=g, u=u: verify_gdd_blocks(g, u, list(b) + [b[0]]))
        mut_dup = list(blocks)
        mut_dup[-1] = mut_dup[0]
        expect_reject(f"{g}^{u} duplicate block", lambda b=mut_dup, g=g, u=u: verify_gdd_blocks(g, u, b))

        b0 = blocks[0]
        swapped = None
        for k in range(1, len(blocks)):
            bk = blocks[k]
            if b0[0] not in bk and bk[0] not in b0:
                nb0 = tuple(sorted((bk[0],) + b0[1:]))
                nbk = tuple(sorted((b0[0],) + bk[1:]))
                if nb0 != b0 and nbk != bk:
                    swapped = list(blocks)
                    swapped[0] = nb0
                    swapped[k] = nbk
                    break
        if swapped is None:
            raise CheckError(f"Could not construct degree-preserving swap for {g}^{u}")
        expect_reject(f"{g}^{u} degree-preserving swap", lambda b=swapped, g=g, u=u: verify_gdd_blocks(g, u, b))

        first_nl = raw.find(b"\n")
        expect_reject(f"{g}^{u} dup point", lambda r=b"0 0 1 2 3\n" + raw[first_nl + 1:], g=g, u=u: parse_blocks_strict(r, g, u))
        expect_reject(f"{g}^{u} oor point", lambda r=f"0 1 2 3 {g * u}\n".encode() + raw[first_nl + 1:], g=g, u=u: parse_blocks_strict(r, g, u))
        expect_reject(f"{g}^{u} unsorted", lambda r=b"1 0 2 3 4\n" + raw[first_nl + 1:], g=g, u=u: parse_blocks_strict(r, g, u))
        expect_reject(f"{g}^{u} double space", lambda r=b"0  1 2 3 4\n" + raw[first_nl + 1:], g=g, u=u: parse_blocks_strict(r, g, u))
        cnt += 10
    print(f"[OK] All {cnt} negative controls rejected")


def verify_lean_lists(
    lean_path: Path,
    expected_fixed: Set[Tuple[int, int]],
    expected_possible: Set[Tuple[int, int]],
    expected_positive: Set[Tuple[int, int]],
) -> None:
    text = lean_path.read_text(encoding="utf-8")
    m_known = re.search(r"def\s+known\s*:\s*List\s+Key\s*:=\s*\[([^\]]+)\]", text)
    if not m_known:
        raise CheckError("Could not parse known in Spectrum.lean")
    if {(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*,\s*(\d+)\)", m_known.group(1))} != expected_fixed:
        raise CheckError("Spectrum.lean known mismatch")

    m_poss = re.search(r"def\s+possible\s*:\s*List\s+Key\s*:=(.*?)def\s+keys", text, flags=re.S)
    if not m_poss:
        raise CheckError("Could not parse possible in Spectrum.lean")
    lean_poss = [
        (int(g), int(u))
        for gs_s, us_s in re.findall(r"rectangle\s*\[([^\]]+)\]\s*\[([^\]]+)\]", m_poss.group(1))
        for g in gs_s.split(",")
        for u in us_s.split(",")
    ]
    if len(lean_poss) != len(set(lean_poss)) or set(lean_poss) != expected_possible:
        raise CheckError("Spectrum.lean possible mismatch")

    m_keys = re.search(r"def\s+keys\s*:\s*List\s+Key\s*:=\s*\[([^\]]+)\]", text)
    if not m_keys:
        raise CheckError("Could not parse keys in Spectrum.lean")
    lean_keys = [(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*,\s*(\d+)\)", m_keys.group(1))]
    if len(lean_keys) != len(set(lean_keys)) or set(lean_keys) != expected_positive:
        raise CheckError("Spectrum.lean keys mismatch")
    print("[OK] Spectrum.lean known (4), possible (29), and keys (27) match live Forbes Theorem 1.2")


def regen_local_vectors(n: Tuple[int, ...], shapes: List[Tuple[Tuple[int, ...], int]], color: int) -> Set[Tuple[int, ...]]:
    target = [2 * n[j] + (5 if j == color else 0) for j in range(5)]
    k = len(shapes)
    cur = [0] * k
    found: Set[Tuple[int, ...]] = set()

    def dfs(idx: int, rem_deg: int, rem: List[int]) -> None:
        if idx == k:
            if rem_deg == 0 and all(v == 0 for v in rem):
                found.add(tuple(cur))
            return
        s, mult = shapes[idx]
        if s[color] == 0:
            cur[idx] = 0
            dfs(idx + 1, rem_deg, rem)
            return
        lim = min(rem_deg, mult)
        for j in range(5):
            if s[j] > 0:
                lim = min(lim, rem[j] // s[j])
        for c in range(lim + 1):
            cur[idx] = c
            dfs(idx + 1, rem_deg - c, [rem[j] - c * s[j] for j in range(5)])
        cur[idx] = 0

    dfs(0, 7, target)
    return found


def parse_and_check_profiles(text: str):
    lines = text.splitlines()
    pos = 0
    profiles = []
    total_local = 0
    for expected_id in range(29):
        if pos >= len(lines):
            raise CheckError(f"Truncated profiles before case {expected_id}")
        hdr = [int(x) for x in lines[pos].split()]
        pos += 1
        if len(hdr) != 7 or hdr[0] != expected_id:
            raise CheckError(f"Bad header at case {expected_id}")
        n, w = tuple(hdr[1:6]), hdr[6]
        exp_n = (7, 2, 2, 2, 2) if expected_id == 0 else ((5, 4, 3, 2, 1) if expected_id == 1 else (3, 3, 3, 3, 3))
        if n != exp_n or not (1 <= w <= 22):
            raise CheckError(f"Case {expected_id} unexpected n={n} or w={w}")
        shapes: List[Tuple[Tuple[int, ...], int]] = []
        seen_s: Set[Tuple[int, ...]] = set()
        for _ in range(w):
            vals = [int(x) for x in lines[pos].split()]
            pos += 1
            if len(vals) != 6:
                raise CheckError(f"Case {expected_id} malformed shape row")
            s, m = tuple(vals[:5]), vals[5]
            if s in seen_s or sum(s) != 5 or m <= 0 or any(s[i] > n[i] for i in range(5)) or sum(i * s[i] for i in range(5)) % 5 != 0:
                raise CheckError(f"Case {expected_id} invalid shape {s} m={m}")
            if expected_id >= 2 and s != (1, 1, 1, 1, 1) and (s.count(0) != 2 or m > 6):
                raise CheckError(f"Case {expected_id} balanced shape {s} violates C++ bounds")
            seen_s.add(s)
            shapes.append((s, m))
        if sum(m for _, m in shapes) != 42 or (1, 1, 1, 1, 1) not in seen_s:
            raise CheckError(f"Case {expected_id} block sum != 42 or missing transversal")
        for a in range(5):
            for b in range(5):
                d = 1 if a == b else 0
                if sum(m * s[a] * (s[b] - d) for s, m in shapes) != 4 * n[a] * (n[b] - d):
                    raise CheckError(f"Case {expected_id} pair equation ({a},{b}) failed")
        menus = []
        for col in range(5):
            d_cnt = int(lines[pos])
            pos += 1
            listed = set()
            for _ in range(d_cnt):
                vec = tuple(int(x) for x in lines[pos].split())
                pos += 1
                if len(vec) != w or vec in listed:
                    raise CheckError(f"Case {expected_id} col {col} bad local vector")
                listed.add(vec)
            if listed != regen_local_vectors(n, shapes, col):
                raise CheckError(f"Case {expected_id} col {col} local vectors mismatch")
            total_local += len(listed)
            menus.append(listed)
        profiles.append((n, shapes, menus))
    if pos != len(lines) or total_local != 2439:
        raise CheckError("Trailing lines or wrong total local vector count")
    return total_local, profiles


def verify_2_15(git_root: Path, replay_args: Sequence[Path]) -> None:
    t215 = git_root / "type-2-15"
    ptxt = (t215 / "profiles.txt").read_text(encoding="ascii").replace("\r\n", "\n")
    if hashlib.sha256(ptxt.encode("ascii")).hexdigest() != PROFILES_LF_SHA256:
        raise CheckError("profiles.txt LF SHA-256 mismatch")
    total_local, profs = parse_and_check_profiles(ptxt)
    expect_reject("profiles damaged header", lambda: parse_and_check_profiles(ptxt.replace("0 7 2 2 2 2 8", "0 7 2 2 2 2 7", 1)))
    expect_reject("profiles damaged mult", lambda: parse_and_check_profiles(ptxt.replace("1 1 1 1 1 8", "1 1 1 1 1 7", 1)))
    print(f"[OK] 2^15 profiles.txt: 29 profiles, 725 pair equations, {total_local} local vectors verified")

    suspicious = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|partial)\b")
    for f in [
        HERE / "Spectrum.lean",
        HERE / "Bridge.lean",
        t215 / "Color.lean",
        t215 / "Profile.lean",
        t215 / "Cases.lean",
        t215 / "Reduction.lean",
        t215 / "Local.lean",
        t215 / "Input.lean",
    ]:
        for ln, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if suspicious.search(line.split("--", 1)[0]):
                raise CheckError(f"Suspicious Lean keyword in {f.name}:L{ln}")
    print("[OK] Static audit of all 8 Lean files: zero sorry/admit/axiom/unsafe/extern/partial")

    if replay_args:
        replay_dir, first_log, second_log = replay_args
        indep_txt = (replay_dir / "independent_profiles.txt").read_text(encoding="ascii").replace("\r\n", "\n")
        _, profs2 = parse_and_check_profiles(indep_txt)
        if profs2 != profs:
            raise CheckError("independent_profiles.txt differs from profiles.txt")
        log1 = first_log.read_text(encoding="utf-8")
        log2 = second_log.read_text(encoding="utf-8")
        for tag, lg in (("first", log1), ("second", log2)):
            if re.search(r"FOUND|sorryAx|Traceback|\blimit\b|SKIP", lg):
                raise CheckError(f"Failure marker in {tag} replay log")
        if "All 29 profiles exhausted." not in log1:
            raise CheckError("First replay incomplete")
        if "ZERO SOLUTIONS" not in log2 or "[STAGE 4 PASS]" not in log2 or "OVERALL INDEPENDENT CHECK: PASS" not in log2:
            raise CheckError("Second replay incomplete")
        m1 = re.findall(r"^search exhausted (\d+) (\d+) \d+ (\d+) ", log1, re.M)
        m2 = re.findall(r"^\[PROFILE (\d+) EXHAUSTED\].* cliques=(\d+) nodes=\d+ finals=(\d+) ", log2, re.M)
        if m1 != m2 or [int(x[0]) for x in m1] != list(range(2, 28)):
            raise CheckError("Balanced counters mismatch")
        if "zero exhausted 3856 212608 " not in log1 or "projections=3856 opts=212608 " not in log2:
            raise CheckError("Case 0 counters mismatch")
        if "one exhausted 578 107328 4305314 27392 28416 27392 0 " not in log1 or "projections=4624 (8*578) B_sols=219136 (8*27392) A_sols=0 " not in log2:
            raise CheckError("Case 1 counters mismatch")
        if "survivors=559872 full_c0_alignments=725594112]" not in log2:
            raise CheckError("Case 24 zero-symmetry audit missing")
        if "cycle exhausted 6867360 3250220 16 " not in log1 or "partial=6867360 full_dd=3250220 cycle_hits=16 " not in log2:
            raise CheckError("Case 28 counters mismatch")
        print("[OK] Both 2^15 C++ replay logs and Lean Stage 4 verified with matching counters and zero solutions")


def main(argv: Sequence[str]) -> None:
    if len(argv) not in (5, 8):
        sys.exit(
            "usage: python -B check_independent.py PINNED_REPO ZENODO_DIR JOURNAL_PDF ARXIV_HTML "
            "[REPLAY_DIR FIRST_LOG SECOND_LOG]"
        )
    git_root, zen_root, pdf_path, html_path = map(Path, argv[1:5])
    replay_args = tuple(map(Path, argv[5:8])) if len(argv) == 8 else ()

    verify_2_11_nonexistence()

    pdf_fixed, pdf_poss = parse_forbes_ajc_pdf(pdf_path)
    html_fixed, html_poss = parse_forbes_arxiv_html(html_path)
    if pdf_fixed != html_fixed or pdf_poss != html_poss:
        raise CheckError("AJC PDF and arXiv HTML Theorem 1.2 disagree")
    for g, u in sorted(pdf_fixed | pdf_poss):
        if not necessary_conditions(g, u)[0]:
            raise CheckError(f"Forbes case ({g},{u}) fails necessary conditions")

    fixed_u6 = {(g, u) for g, u in pdf_fixed if u >= 6}
    poss_u6 = {(g, u) for g, u in pdf_poss if u >= 6}
    if fixed_u6 != {(2, 11)} or (pdf_poss - poss_u6) != {(10, 5)} or len(poss_u6) != 28 or (2, 15) not in poss_u6:
        raise CheckError("Unexpected Forbes scope breakdown")
    expected_positive = poss_u6 - {(2, 15)}
    print(f"[OK] Live AJC PDF and arXiv HTML agree: 4 fixed ({len(fixed_u6)} with u>=6), 29 possible (28 with u>=6, 27 positive)")

    verify_lean_lists(HERE / "Spectrum.lean", pdf_fixed, pdf_poss, expected_positive)

    head = subprocess.check_output(["git", "-C", str(git_root), "rev-parse", "HEAD"], text=True).strip()
    t215 = subprocess.check_output(["git", "-C", str(git_root), "rev-parse", "HEAD:type-2-15"], text=True).strip()
    st = subprocess.check_output(["git", "-C", str(git_root), "status", "--porcelain"], text=True).strip()
    if head != PINNED_REV or t215 != PINNED_T215_TREE or st:
        raise CheckError(f"Unexpected git state: HEAD={head} type-2-15={t215} dirty={bool(st)}")
    print(f"[OK] Pinned git repo clean at {head}")

    rows = load_manifest(HERE / "manifest.tsv")
    if {(int(r["g"]), int(r["u"])) for r in rows} != expected_positive:
        raise CheckError("manifest.tsv keys != expected 27 positive types")

    total_blocks = 0
    total_cross = 0
    parsed: Dict[Tuple[int, int], Tuple[bytes, List[Tuple[int, int, int, int, int]]]] = {}
    for row in rows:
        g, u = int(row["g"]), int(row["u"])
        raw = read_witness_bytes(row, git_root, zen_root)
        blocks = parse_blocks_strict(raw, g, u)
        nb, nc = verify_gdd_blocks(g, u, blocks)
        total_blocks += nb
        total_cross += nc
        parsed[(g, u)] = (raw, blocks)
    if total_blocks != 537640 or total_cross != 5376400:
        raise CheckError(f"Totals mismatch: {total_blocks} blocks, {total_cross} pairs")
    print(f"[OK] All 27 positive witnesses verified: {total_blocks:,} blocks, {total_cross:,} cross-team pairs")

    run_negative_controls(rows, parsed, expected_positive, git_root, zen_root)
    verify_2_15(git_root, replay_args)
    print("PASS  Independent check complete (27 witnesses, 2^11 determinant, Forbes PDF/HTML, Lean static audit, 2^15 interface).")


if __name__ == "__main__":
    main(sys.argv)
