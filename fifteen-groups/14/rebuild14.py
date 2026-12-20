"""Independent from-scratch reconstruction of the 14^15 5-GDD from PROOF14.md.

Self-contained (works under `python -I`). Verifies every algebraic assertion in
PROOF14.md, checks the transitivity proof at 0, expands all 8 starters over all
420 elements of A_5 x Z_7, checks orbit sizes and disjointness, verifies all
21,945 pairs on the rebuilt schedule, and confirms exact byte-for-byte agreement
with blocks_14_15.txt.
"""

from __future__ import annotations

import hashlib
import itertools
from pathlib import Path

PROOF_R_STRINGS = [
    "01234", "01342", "01423", "02143", "02314", "02431", "03124", "03241", "03412", "04132",
    "04213", "04321", "12034", "12340", "12403", "13042", "13204", "13420", "14023", "14230",
    "14302", "23014", "23140", "23401", "24031", "24103", "24310", "34012", "34120", "34201",
]

PROOF_STARTERS = [
    ((0, 56, 98, 182, 203), 42, 1),
    ((0, 21, 105, 168, 196), 42, 1),
    ((0, 35, 126, 154, 189), 84, 2),
    ((0, 7, 16, 50, 120), 210, 5),
    ((0, 8, 34, 46, 49), 420, 10),
    ((0, 23, 96, 138, 206), 420, 10),
    ((0, 29, 81, 89, 192), 420, 10),
    ((0, 37, 103, 141, 200), 420, 10),
]


def is_even_perm(p: tuple[int, ...]) -> bool:
    inv_cnt = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                inv_cnt += 1
    return inv_cnt % 2 == 0


def comp(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    """Right-to-left composition: (p * q)(x) = p(q(x))."""
    return tuple(p[q[x]] for x in range(5))


def inv(p: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * 5
    for i, v in enumerate(p):
        out[v] = i
    return tuple(out)


def check_all_pairs(blocks: list[tuple[int, int, int, int, int]]) -> None:
    v = 210
    assert len(blocks) == 2058
    deg = [0] * v
    pair_counts = [0] * (v * v)
    for blk in blocks:
        assert len(blk) == 5 and list(blk) == sorted(blk) and len(set(blk)) == 5
        assert len({p % 15 for p in blk}) == 5
        for p in blk:
            assert 0 <= p < v
            deg[p] += 1
        for i in range(5):
            a = blk[i]
            for j in range(i + 1, 5):
                pair_counts[a * v + blk[j]] += 1
    assert all(d == 49 for d in deg)
    cross_once = 0
    same_zero = 0
    for a in range(v):
        for b in range(a + 1, v):
            c = pair_counts[a * v + b]
            if a % 15 == b % 15:
                assert c == 0
                same_zero += 1
            else:
                assert c == 1
                cross_once += 1
    assert cross_once == 20580 and same_zero == 1365


def main() -> int:
    here = Path(__file__).resolve().parent
    target_path = here / "blocks_14_15.txt"

    # 1. Build A_5 from scratch
    a5 = [p for p in itertools.permutations(range(5)) if is_even_perm(p)]
    assert len(a5) == 60
    a5_set = set(a5)
    e = (0, 1, 2, 3, 4)
    h = (1, 0, 3, 2, 4)  # (0 1)(2 3)
    k = (2, 3, 0, 1, 4)  # (0 2)(1 3)
    hk = comp(h, k)
    assert h in a5_set and k in a5_set and hk in a5_set
    assert comp(h, h) == e and comp(k, k) == e and comp(k, h) == hk and comp(hk, hk) == e

    H = {e, h}
    V = {e, h, k, hk}
    assert len(H) == 2 and len(V) == 4
    assert all(comp(x, y) in V for x in V for y in V)

    # 2. Construct the 30 canonical left-coset representatives of H in A_5
    coset_reps = sorted({min(p, comp(p, h)) for p in a5})
    assert len(coset_reps) == 30
    assert all(p[0] < p[1] for p in coset_reps)
    rep_strings = ["".join(str(x) for x in p) for p in coset_reps]
    assert rep_strings == PROOF_R_STRINGS, "Coset representative table mismatch vs PROOF14.md"
    rep_index = {p: i for i, p in enumerate(coset_reps)}

    # 3. Verify the 15 groups pV and the mate map
    mates: list[int] = []
    group_pairs: set[tuple[int, int]] = set()
    for i, r in enumerate(coset_reps):
        mate_rep = min(comp(r, k), comp(r, hk))
        j = rep_index[mate_rep]
        assert j != i
        rV = {comp(r, v) for v in V}
        two_cosets = {r, comp(r, h), mate_rep, comp(mate_rep, h)}
        assert rV == two_cosets
        mates.append(j)
        group_pairs.add((min(i, j), max(i, j)))

    assert len(group_pairs) == 15
    assert mates[0] == 21, f"expected mate of 0 to be 21, got {mates[0]}"
    assert all(mates[mates[i]] == i for i in range(30))

    # Verify group partition is preserved by left action of A_5
    for a in a5:
        for i0, i1 in group_pairs:
            j0 = rep_index[min(comp(a, coset_reps[i0]), comp(comp(a, coset_reps[i0]), h))]
            j1 = rep_index[min(comp(a, coset_reps[i1]), comp(comp(a, coset_reps[i1]), h))]
            assert (min(j0, j1), max(j0, j1)) in group_pairs

    # 4. Run the exact "Proof by the blocks through 0" calculation from PROOF14.md
    partners: list[int] = []
    seen_counts: list[int] = []
    for starter, _exp_orb, exp_zero in PROOF_STARTERS:
        assert len(set(starter)) == 5
        seen: set[tuple[int, ...]] = set()
        for x in starter:
            u = inv(coset_reps[x // 7])
            for a in (u, comp(h, u)):
                row = []
                for y in starter:
                    p = comp(a, coset_reps[y // 7])
                    j = rep_index[min(p, comp(p, h))]
                    row.append(7 * j + ((y - x) % 7))
                seen.add(tuple(sorted(row)))
        assert len(seen) == exp_zero, f"starter {starter}: got {len(seen)} blocks through 0, expected {exp_zero}"
        seen_counts.append(len(seen))
        for row in seen:
            assert row[0] == 0
            partners.extend(row[1:])

    expected_partners = list(range(7, 147)) + list(range(154, 210))
    assert len(partners) == 196
    assert sorted(partners) == expected_partners
    print(f"PROOF AT 0 VERIFIED: counts_through_0={seen_counts} (sum={sum(seen_counts)}), partners=196 exact non-teammates")

    # 5. Full expansion of all 8 starters under all 420 elements of A_5 x Z_7
    all_internal_blocks: set[tuple[int, int, int, int, int]] = set()
    orbit_sizes: list[int] = []
    for starter, exp_orb, _exp_zero in PROOF_STARTERS:
        orb: set[tuple[int, int, int, int, int]] = set()
        for a in a5:
            coset_map = [rep_index[min(comp(a, r), comp(comp(a, r), h))] for r in coset_reps]
            for z in range(7):
                img = tuple(sorted(7 * coset_map[x // 7] + ((x % 7 + z) % 7) for x in starter))
                assert len(img) == 5
                orb.add(img)
        assert len(orb) == exp_orb, f"starter {starter}: orbit size {len(orb)}, expected {exp_orb}"
        assert all_internal_blocks.isdisjoint(orb), "overlapping orbits!"
        all_internal_blocks.update(orb)
        orbit_sizes.append(len(orb))

    assert len(all_internal_blocks) == 2058
    print(f"FULL EXPANSION VERIFIED: orbit_sizes={orbit_sizes}, total_distinct_blocks={len(all_internal_blocks)}")

    # 6. File-label bijection from PROOF14.md
    sorted_groups = sorted(group_pairs)
    assert len(sorted_groups) == 15
    internal_to_file = [0] * 210
    for t, (i0, i1) in enumerate(sorted_groups):
        for e_rank, i in enumerate((i0, i1)):
            for b in range(7):
                internal_to_file[7 * i + b] = t + 15 * (b + 7 * e_rank)
    assert sorted(internal_to_file) == list(range(210)), "file-label map is not a bijection"

    for t, (i0, i1) in enumerate(sorted_groups):
        pts = [internal_to_file[7 * i + b] for i in (i0, i1) for b in range(7)]
        assert all(p % 15 == t for p in pts) and len(set(pts)) == 14

    file_blocks = sorted(tuple(sorted(internal_to_file[x] for x in blk)) for blk in all_internal_blocks)
    check_all_pairs(file_blocks)

    rebuilt_bytes = ("\n".join(" ".join(str(x) for x in blk) for blk in file_blocks) + "\n").encode("ascii")
    rebuilt_sha = hashlib.sha256(rebuilt_bytes).hexdigest()

    disk_bytes = target_path.read_bytes()
    disk_sha = hashlib.sha256(disk_bytes).hexdigest()
    assert rebuilt_bytes == disk_bytes, f"BYTE MISMATCH: rebuilt {rebuilt_sha} vs disk {disk_sha}"

    print(f"REBUILD BYTE-EXACT MATCH: {len(rebuilt_bytes)} bytes, sha256={rebuilt_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
