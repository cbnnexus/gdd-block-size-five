"""5-GDD of type 38^11. See BINARY.md. Python 3.10+."""
from itertools import combinations, product
from pathlib import Path
import re

from plane import fill

def rot(v, k):
    """Rotate the even-weight five-bit word encoded by its low four bits."""
    w = v | ((v.bit_count() & 1) << 4)
    return ((w << k) | (w >> (5-k))) & 15

def sigma(x, k):
    t, a = divmod(x, 32)
    return ((t * 4**k) % 11, a // 16, rot(a % 16, k))

def parse38(data):
    lines = data.split(b'\n')
    if len(lines) != 7 or lines[-1]:
        raise ValueError("need six LF-terminated rows")
    for i, line in enumerate(lines[:-1]):
        if not re.fullmatch(rb'(?:-1|0|[1-9][0-9]{0,2})(?: (?:0|[1-9][0-9]{0,2})){4}', line):
            raise ValueError("bad row")
        raw = list(map(int, line.split()))
        if (raw[0] == -1) != (i >= 3) or max(raw) >= 352:
            raise ValueError("bad label")
        finite = raw[int(i >= 3):]
        if len({x // 32 for x in finite} | ({0} if i >= 3 else set())) != 5:
            raise ValueError("repeated team")
        if i < 2 and {sigma(x, 0) for x in finite} != {sigma(x, 1) for x in finite}:
            raise ValueError("expected fixed row")
        for k in range(1 if i < 2 else 5):
            yield [sigma(x, k) for x in finite], i-3

def starters(data):
    seen = set()
    for pts, h in parse38(data):
        for (x,p,u),(y,q,v) in combinations(pts,2):
            d = (y-x) % 11
            key = (min(d,11-d), p^q, u^v)
            if key in seen:
                raise ValueError("repeated finite difference")
            seen.add(key)
        if h >= 0:
            for t,p,v in pts:
                key = (11+h, t, p)
                if key in seen:
                    raise ValueError("repeated mixed difference")
                seen.add(key)
        yield pts,h
    if len(seen) != 220:
        raise ValueError("missing difference")

def blocks(data):
    for pts,h in starters(data):
        for a,b,c in product(range(11),range(2),range(16)):
            row = [11*(16*(p^b)+(v^c))+(t+a)%11 for t,p,v in pts]
            if h >= 0:
                row.append(11*(32+2*h+b)+a)
            yield sorted(row)
    for row in fill(6):
        yield sorted(11*(32+i)+t for i,t in row)

def generate(data):
    return ''.join(' '.join(map(str,row))+'\n' for row in blocks(data)).encode()

if __name__ == '__main__':
    Path('blocks38.txt').write_bytes(generate(Path('38.txt').read_bytes()))
