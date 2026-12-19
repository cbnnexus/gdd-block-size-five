"""Regenerate and exhaustively check six designs. Python 3.10+, standard library."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import sys

import binary
import generate
import plane
import twisted
from check import check

ROOT = Path(__file__).resolve().parent
DIGEST = {
    14: '992a0c8d3b14eed0ab49d22f036dd6fd3dc3b198a6ee362601c30b1938d6a20c',
    18: 'ac65091d79716ca07125acf1389b1e2eb2a66900dac5b013cd43417020a8f795',
    22: '1dd82f1557034d1d71e1d822faa19f71ed2459e3313da85babfd2adc1e04893e',
    26: '6d04d8a74bd522682ee0bb08e23cacc66b03f439fb7782f137cc9382936dbff4',
    38: 'da954b969260206eda0f597e739f6aec04335b2272b852c2de8b8a62befaefd4',
    58: '4f6f21d87b24482d9fc15ddc65b006f30dc94e5c2893859d56df60ceab6655a2',
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def read(name):
    return (ROOT / name).read_bytes()

def make(g, raw):
    if g in (14, 18):
        return generate.generate(g, raw)
    if g in (22, 26):
        return twisted.generate(g, raw)
    if g == 38:
        return binary.generate(raw)
    if g == 58:
        return plane.encode(plane.blocks())
    raise ValueError(g)

def damaged(g, data, expanded):
    lines = data.splitlines(keepends=True)
    yield b''
    yield data[:-1]
    yield data + b'\n'
    yield data + lines[0]
    yield data[len(lines[0]):]
    yield data.replace(b' ', b'  ', 1)
    yield data.replace(b'\n', b'\r\n', 1)
    yield data.replace(b' ', b'\t', 1)
    tail = data[len(lines[0]):]
    for row in [lines[1], b'0 1 2 3 4 5\n', b'1 2 3 4\n', b'0 0 1 2 3\n',
                b'00 1 2 3 4\n', b'-2 1 2 3 4\n', b'999 1 2 3 4\n']:
        yield row + tail
    if expanded:
        yield b'0 1 2 3 11\n' + tail
        yield f'0 1 2 3 {11*g}\n'.encode() + tail
        # Exchange two members of one team between blocks. This preserves
        # every point count, number of blocks and team pattern.
        rows = [list(map(int, line.split())) for line in lines]
        x = rows[0][0]
        y = (x+11) % (11*g)
        k = next(i for i,r in enumerate(rows) if y in r)
        rows[0][0] = y
        rows[k][rows[k].index(y)] = x
        yield plane.encode(rows)
    else:
        first = list(map(int,lines[0].split()))
        first[0] = (first[0]+(1 if g == 38 else 11)) % (11*g)
        yield plane.encode([first]) + tail

def negatives(g, data, expanded):
    for n, bad in enumerate(damaged(g, data, expanded), 1):
        try:
            if expanded:
                check(g, bad)
            else:
                make(g, bad)
        except ValueError:
            continue
        raise ValueError(f'g={g} passed damaged input {n}, expanded={expanded}')
    return n

def certificate26():
    base = [list(map(int, line.split())) for line in read('26.txt').splitlines()]
    tables = [{}, {}, {}, {}]
    for i,row in enumerate(base):
        for b in [row] + ([] if i < 4 else [
            [143*(1-x//143)+(12*x)%143 for x in row]]):
            for x,y in combinations(sorted(b),2):
                d,z = (y-x)%11,(y-x)%13
                if x//143 == y//143:
                    col = x//143
                    if (d>5) != bool(col):
                        z = -z % 13
                else:
                    col = 2 + int(d>5)
                key = min(d,11-d), z
                require(key not in tables[col], 'repeated difference')
                tables[col][key] = 'C' if i < 4 else chr(97+i-4)
    a,b,x,y = tables
    require(a == b and x == y and len(a) == len(x) == 65, 'asymmetric table')
    for d in range(1,6):
        line = str(d) + '    ' + '   '.join(
            ''.join(t[d,z] for z in range(13)) for t in (a,x))
        require(line in read('REFLECTED.md').decode().splitlines(), 'W or X mismatch')

def certificate38():
    doc = read('BINARY.md')
    require(b'~~~text\n' + read('38.txt') + b'~~~' in doc, 'seed mismatch')
    lines = re.findall(rb'^ [1-6]    ([0-9,]+)', doc, re.M)
    require(len(lines) == 6, 'missing D table')
    for i,line in enumerate(read('38.txt').splitlines()):
        pts = [binary.sigma(x,0) for x in map(int,line.split()) if x >= 0]
        labels = []
        for (x,p,u),(y,q,v) in combinations(pts,2):
            k = next(k for k in range(5) if (y-x)*4**k % 11 in (1,10))
            labels.append(16*(p^q) + binary.rot(u^v,k))
        row = list(map(int,lines[i].split(b',')))
        require(sorted(labels) == sorted(row * (5 if i<2 else 1)), 'D table mismatch')

def main(write):
    certificate26()
    certificate38()
    rejected = 0
    for g,h in DIGEST.items():
        raw = None if g == 58 else read(f'{g}.txt')
        data = make(g,raw)
        check(g,data)
        require(sha256(data).hexdigest() == h, f'g={g} digest mismatch')
        if raw is not None:
            rejected += negatives(g,raw,False)
        rejected += negatives(g,data,True)
        if write:
            (ROOT / f'blocks{g}.txt').write_bytes(data)
    print(f'All six digests match. Rejected {rejected} damaged inputs.')

if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--write']):
        raise SystemExit('usage: python verify_all.py [--write]')
    main('--write' in sys.argv)

