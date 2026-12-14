"""All-weight-two rank certificate using the independently audited prism rows."""
from csv import reader
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
p = 1_000_000_007
D = 196884

def residue(value):
    a = Fraction(value)
    return a.numerator * pow(a.denominator, -1, p) % p

with (Path(__file__).resolve().parents[1]/'free-points'/'matrix.csv').open() as file:
    rows = reader(file)
    next(rows)
    values = {name: list(map(residue, row)) for name, handles, *row in rows}
t = values['d']
assert len(t) == 70 and all(0 < a < D for a in t)
vectors = []
for name, k in [('',0), ('p4',5), ('p6',7), ('p7',8), ('p8',9),
                ('p9',10), ('p4*p4',10), ('p10',11)]:
    base = values[name] if name else [1]*70
    for r in range(24-2*k-int(name in ("p8","p9"))):
        vals = [v*pow(a,r+1,p)*(D-a) % p for a,v in zip(t,base)]
        vectors.append((2+2*k+r,name,r,vals))
basis = {}
det = 1
for cost, name, r, v in sorted(vectors):
    for j,a in enumerate(v):
        if a == 0:
            continue
        if j not in basis:
            det = det * a * (-1)**sum(k>j for k in basis) % p
            basis[j] = (cost, [b*pow(a,-1,p)%p for b in v])
            break
        for i,b in enumerate(basis[j][1]):
            v[i] = (v[i] - a*b) % p

for g in (24,25):
    print('genus',g,'active rank mod',p, sum(h<=g for h,_ in basis.values()))
print('selected active minor mod',p,det)
assert len(vectors)==len(basis)==70 and det==365535384
