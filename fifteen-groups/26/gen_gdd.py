"""Deterministic generator: expand a recipe (points 0..15g-1, team = x mod 15, blocks B + 2j mod 15g)
into the explicit block list, one sorted block per line, lines sorted. Standard library only.

Usage: python -I gen_gdd.py gdd_26_15.json blocks_26_15.txt
The text file has one block per line: five decimal labels in increasing order, single spaces, LF endings.
It also writes blocks_26_15.json ({"g": g, "blocks": [...]}) for check_gdd.py, and prints SHA-256 of the text.
"""
import hashlib
import json
import sys


def main():
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        r = json.load(f)
    g = r["g"]
    n = 15 * g
    blocks = []
    for b in r["base_blocks"]:
        for j in range(n // 2):
            blocks.append(sorted((x + 2 * j) % n for x in b))
    for b in r.get("short_blocks", []):
        for j in range(n // 10):
            blocks.append(sorted((x + 2 * j) % n for x in b))
    blocks.sort()
    text = "".join(" ".join(map(str, b)) + "\n" for b in blocks).encode("ascii")
    out = sys.argv[2]
    with open(out, "wb") as f:
        f.write(text)
    with open(out.rsplit(".", 1)[0] + ".json", "w", encoding="utf-8", newline="\n") as f:
        json.dump({"g": g, "blocks": blocks}, f, separators=(",", ":"))
    print(f"{len(blocks)} blocks, sha256 {hashlib.sha256(text).hexdigest()}")


if __name__ == "__main__":
    main()
