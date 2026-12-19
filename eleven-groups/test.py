"""Run the two positive checks and negative controls with Python 3."""
from check import check
from generate import generate
from pathlib import Path
from hashlib import sha256

def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return 1
    raise RuntimeError(f'{f.__name__} accepted an invalid input')

def damage(data,n):
    first,second,rest=data.split(b'\n',2)
    yield b''
    yield data[:-1]
    yield data+b'\n'
    yield data.replace(b' ',b'  ',1)
    for line in (second,b' '.join(reversed(second.split())),first+b' 1',
                 b'-1 2 3 4 5',b'1 2 3 4',b'0 1 2 3 11',b'1 1 2 3 4',
                 b'00 1 2 3 4',b'0 1 2 3 '+str(n).encode()):
        yield b'\n'.join((line,second,rest))
    yield b'\n'.join([second,rest])

for g in (14,18):
    recipe = Path(f'{g}.txt').read_bytes()
    data = generate(g,recipe)
    print(f'{g} SHA256 {sha256(data).hexdigest()}')
    check(g,data)
    bad = sum(reject(generate,g,b) for b in damage(recipe,11*g))
    bad += sum(reject(check,g,b) for b in damage(data,11*g))
    # Change each starter label to another player on the same team.
    for i,row in enumerate(recipe.splitlines()):
        for j in range(5):
            values=row.split()
            values[j]=str((int(values[j])+11)%(11*g)).encode()
            bad+=reject(generate,g,recipe.replace(row,b' '.join(values),1))
    # Preserve team membership, sizes and replication while damaging pairs.
    rows=data.splitlines()
    for i in range(0,len(rows),50):
        x=rows[i].split()[0]
        y=str((int(x)+11)%(11*g)).encode()
        k=next(k for k,r in enumerate(rows) if y in r.split())
        alt=rows.copy()
        alt[i]=b' '.join(y if v==x else v for v in rows[i].split())
        alt[k]=b' '.join(x if v==y else v for v in rows[k].split())
        bad+=reject(check,g,b'\n'.join(alt)+b'\n')
    print(f'{bad} bad inputs rejected')
