"""Python >=3.10. Check all positive exceptions from raw pinned files."""
from hashlib import sha256
from io import BytesIO
from itertools import combinations, product
from pathlib import Path
import re
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
REV = "6affd10dad834739868ca17fa30d08715e0c51a8"
ZEN = {(2,75): "25340525/blocks.txt", (6,35): "25356025/blocks.txt",
       (6,95): "25366174/gdd-6-95.zip"}
# Seven lines of Forbes, Thm 1.2, in printed order. Exponents second.
LINES = [([3],[65]), ([2],[15,75,95,115]), ([6],[35,95]),
         ([14,18,22,26,38,58],[11,15]), ([74,82,86,94],[15]),
         ([10],[5,7,27,39,47]), ([50],[27])]
FIXED = {(2,5),(2,11),(3,5),(6,5)}

def need(condition, reason):
    if not condition:
        raise ValueError(reason)

def exceptions(lines=LINES):
    raw = [p for gs,us in lines for p in product(gs,us)]
    possible = set(raw)
    need(len(raw) == len(possible) == 29 and possible.isdisjoint(FIXED), "exception lists")
    need(all(g*(u-1)%4 == g*g*u*(u-1)%20 == 0 and u >= 5
             for g,u in possible | FIXED), "inadmissible exception")
    scope = {p for p in possible if p[1] >= 6}
    need(possible - scope == {(10,5)} and (2,15) in scope, "scope")
    need({p for p in FIXED if p[1] >= 6} == {(2,11)}, "fixed exclusions")
    return scope - {(2,15)}

def read_manifest(rows):
    entries = {}
    for line in rows:
        g,u,name,member,outer,inner = line.split("\t")
        key = (int(g),int(u))
        need(key not in entries and (g,u) == tuple(map(str,key)), "duplicate or malformed key")
        need(re.fullmatch(r"[a-z0-9_-]+(?:/[a-z0-9_-]+)*\.(?:zip|txt)",name), name)
        need(all(re.fullmatch("[0-9a-f]{64}",h) for h in (outer,inner)), "bad digest")
        if key in ZEN:
            need(name == ZEN[key], "Zenodo record")
        else:
            need(name.startswith(("type-", "eleven-groups/", "groups-of-ten/",
                                  "fifteen-groups/")) and name.endswith(".txt"), name)
        need(member == ("blocks.txt" if key == (6,95) else "-"), "member")
        entries[key] = name,member,outer,inner
    need(entries.keys() == exceptions(), "manifest differs from required types")
    for k in (0,3):
        need(len({row[k] for row in entries.values()}) == 27, "duplicate file")
    return entries

def pinned(data, digest):
    need(sha256(data).hexdigest() == digest, "SHA-256 mismatch")
    return data

def blocks(key, row, git, zen):
    name,member,outer,inner = row
    data = pinned(((zen if key in ZEN else git)/name).read_bytes(),outer)
    if member != "-":
        with ZipFile(BytesIO(data)) as z:
            need(z.namelist().count(member) == 1, "ambiguous ZIP member")
            data = z.read(member)
    return pinned(data,inner)

NUMBER = rb"(?:0|[1-9][0-9]{0,3})"
ROW = re.compile(NUMBER + (b" " + NUMBER)*4)

def verify(g,u,data):
    v = g*u
    count = v*g*(u-1)//20
    need(data.endswith(b"\n") and data.count(b"\n") == count, "number of rows")
    sep = b"\r\n" if b"\r" in data else b"\n"
    rows = data.split(sep)
    need(len(rows) == count+1 and rows.pop() == b"", "line endings")
    degree = [0]*v
    pairs = [bytearray(v) for _ in range(v)]
    for line in rows:
        need(ROW.fullmatch(line), "bad syntax")
        block = list(map(int,line.split(b" ")))
        need(block[-1] < v and all(a < b for a,b in zip(block,block[1:])), "labels")
        for a in block:
            degree[a] += 1
        for a,b in combinations(block,2):
            if pairs[a][b]:
                raise ValueError("repeated pair")
            pairs[a][b] += 1
            pairs[b][a] += 1
    need(all(4*r == g*(u-1) for r in degree), "point degree")
    # For a valid design, the zero entries of each row (including the
    # diagonal) are precisely that point's group. Build a partition and
    # check the matrix against it, including every within-group pair.
    team = [-1]*v
    groups = 0
    for a in range(v):
        if team[a] != -1:
            continue
        mates = [b for b,f in enumerate(pairs[a]) if not f]
        need(len(mates) == g and all(team[b] < 0 for b in mates), "group")
        for b in mates:
            team[b] = groups
        groups += 1
    need(groups == u, "group count")
    for a in range(v):
        for b in range(a+1,v):
            if pairs[a][b] != (team[a] != team[b]):
                raise ValueError("wrong pair multiplicity")
    return count,degree[0]

def reject(f,*args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError("accepted a negative control in " + f.__name__)

def damage(g,u,data):
    first,second,tail = data.split(b"\n",2)
    cr = b"\r" if first.endswith(b"\r") else b""
    a,b = [list(map(int,x.split())) for x in (first,second)]
    def encode(t):
        return b" ".join(str(x).encode() for x in sorted(t)) + cr
    # Trade one point each way. Row sizes, degrees, sorting and ranges
    # survive. At least one pair changes multiplicity.
    x,y = min(set(a)-set(b)),min(set(b)-set(a))
    c,d = (set(a)-{x})|{y},(set(b)-{y})|{x}
    for left,right in [(first,first),(b"0"+first,second),(first+b" extra",second),
                       (encode([a[0]]+a[:-1]),second),(encode(a[1:]+[g*u]),second),
                       (encode(c),encode(d))]:
        reject(verify,g,u,b"\n".join([left,right,tail]))
    reject(verify,g,u,tail)
    reject(verify,g,u,data+b"\n")
    reject(verify,u,g,data)
    reject(pinned,data+b"\n",sha256(data).hexdigest())

def main(git,zen):
    header,*rows = (HERE/"manifest.tsv").read_text("ascii").splitlines()
    need(header == "g\tu\tpath\tmember\tsha256_file\tsha256_blocks", "header")
    entries = read_manifest(rows)
    reject(read_manifest,rows[:-1])
    reject(read_manifest,rows+[rows[0]])
    reject(read_manifest,[rows[0].replace("2\t75\t","75\t2\t")]+rows[1:])
    total = 0
    for (g,u),row in sorted(entries.items()):
        data = blocks((g,u),row,git,zen)
        n,r = verify(g,u,data)
        damage(g,u,data)
        total += n
        print(f"{g}^{u}  blocks={n}  degree={r}  cross_pairs={10*n}")
    print(f"PASS  {len(entries)} designs, {total} blocks, {10*total} cross pairs, controls rejected")
    print("Positive cases only. Check the literature and both exclusions separately.")

if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: python verify.py PATH_TO_PINNED_REPO ZENODO_PARENT")
    main(*map(Path,sys.argv[1:]))
