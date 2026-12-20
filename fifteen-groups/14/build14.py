"""Generate an index-one 5-GDD of type 14^15 on A5/H x Z7."""
from itertools import permutations, product
from pathlib import Path
from hashlib import sha256

H = (1,0,3,2,4)
K = (2,3,0,1,4)
SEEDS = [
    (42, (0,56,98,182,203)),
    (42, (0,21,105,168,196)),
    (84, (0,35,126,154,189)),
    (210,(0,7,16,50,120)),
    (420,(0,8,34,46,49)),
    (420,(0,23,96,138,206)),
    (420,(0,29,81,89,192)),
    (420,(0,37,103,141,200)),
]


def mul(p,q):
    return tuple(p[i] for i in q)


def coset(p):
    return min(p,mul(p,H))


def team(p):
    return min(coset(p),coset(mul(p,K)))


def generate():
    group = [p for p in permutations(range(5))
             if sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2 == 0]
    reps = sorted(set(map(coset, group)))
    teams = sorted(set(map(team, group)))
    if (len(group),len(reps),len(teams)) != (60,30,15):
        raise ValueError('group sizes')
    def label(p,b):
        t = teams.index(team(p))
        return t+15*(b+7*(p != teams[t]))
    if sorted(label(p,b) for p,b in product(reps,range(7))) != list(range(210)):
        raise ValueError('bad labelling')
    def image(x,a,z):
        return label(coset(mul(a,reps[x//7])),(x+z)%7)
    rows = []
    for size, seed in SEEDS:
        orbit = {tuple(sorted(image(x,a,z) for x in seed))
                 for a,z in product(group,range(7))}
        if len(orbit) != size:
            raise ValueError((size,len(orbit)))
        rows.extend(orbit)
    return sorted(rows)


if __name__ == '__main__':
    data = ''.join(' '.join(map(str,row))+'\n' for row in generate()).encode()
    Path(__file__).with_name('blocks_14_15.txt').write_bytes(data)
    print(len(data),sha256(data).hexdigest())
