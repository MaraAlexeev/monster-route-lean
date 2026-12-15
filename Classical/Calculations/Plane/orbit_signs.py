# SPDX-License-Identifier: Apache-2.0
"""Checks for the 78 exceptional coordinates. Python 3.10+, NumPy, no group package."""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable Python assertions")
import fromflag as f

def product(S):
    z = 0
    for i in S:
        z = f.mul(z, f.star(i))
    return z % f.Z

P = range(13)
lines = [{(d - j) % 13 for d in f.D} for j in P]
w = [product(L) for L in lines]
assert w[0] == f.omega
assert all((f.singer(w[i]) % f.Z) == w[(i+1) % 13] for i in P)
stars = set(f.span([f.star(i) % f.Z for i in P]))
assert set(f.span(w)) == stars and len(stars) == 4096
pointpairs = {product(S) for S in combinations(P, 2)}
linepairs = {w[i]^w[j] for i,j in combinations(P, 2)}
assert len(pointpairs) == len(linepairs) == 78
assert not (pointpairs & linepairs)
assert stars & f.index.keys() == (pointpairs | linepairs)
def kind(x):
    return f.short[f.index[x]][1]
assert Counter(map(kind, pointpairs)) == {"pair":6, "octad":72}
assert Counter(map(kind, linepairs)) == {"octad":78}
print("Short star labels consist of 78 point pairs and 78 line differences.")

def octad(x):
    _, shape, d, E = f.short[f.index[x]]
    assert shape == "octad"
    return d, E

# Verify the geometric formula at the distinguished line.
for j in range(1,13):
    A = lines[j] - f.D
    F = f.affine - A
    r, = lines[j] & f.D
    d = f.points(F)
    assert octad(w[0]^w[j])[0] == d
    expected = f.pauli(d,0) if r else f.pauli(d ^ f.omega, f.points(F))
    assert expected == w[0]^w[j]
    assert f.theta[d] == f.points(F | ({r} if r else f.infty))

def rotate(x):
    return f.singer(x) % f.Z
def orbit(x):
    y = x
    out = set()
    for _ in P:
        out.add(y)
        y = rotate(y)
    assert y == x and len(out) == 13
    return out

unseen = set(f.index)
entire = []
while unseen:
    O = orbit(next(iter(unseen)))
    unseen.difference_update(O)
    if all(kind(x) == 'octad' for x in O):
        entire.append(O)
basis = [orbit(w[1]^w[j]) for j in range(2,8)]
assert len(entire) == 6 and all(O in entire for O in basis)
assert set.union(*basis) == linepairs
assert all(len({octad(x)[0] for x in O}) == 13 for O in basis)
assert Counter(Counter(octad(x)[0] for x in linepairs).values()) == {1:54,2:12}
print("Six disjoint 13-cycles, each touching 13 distinct octads. Union touches 66 octads.")

def move(x, e=1):
    d,E = octad(x)
    A = f.code[d] & f.B[e-1]
    F = E ^ A
    dest = f.pauli(d ^ (f.omega if F.bit_count() & 2 else 0), F)
    assert kind(dest) == "octad" and octad(dest)[0] == d
    return (-1)**(A.bit_count()//2), dest

probes = [w[1]^w[j] for j in range(2,8)]
assert all(move(x)[1] not in linepairs for x in probes)
assert [move(x)[0] for x in probes] == [1,-1,-1,-1,-1,-1]
def probe(gauge):
    result = []
    for x in probes:
        s,y = move(x)
        result.append(s * (-1)**((x in gauge) + (y in gauge)))
    return tuple(result)
results = set()
for mask in range(64):
    gauge = set().union(*(O for j,O in enumerate(basis) if mask >> j & 1))
    assert {rotate(x) for x in gauge} == gauge
    results.add(probe(gauge))
assert len(results) == 64
print("Six signs of V⁻¹ p₁ V distinguish all 64 gauges.")
print("Expected signs on w₁ + wⱼ for j=2,...,7:", probe(set()))

# Unrestricted simultaneous equivalence, OrbitSigns §6.
import numpy as np
R = f.lattice() % 3
def connected_steps(edges):
    edges = edges | edges.T
    seen = np.zeros(len(edges), dtype=bool)
    seen[0] = True
    sizes = [1]
    while not seen.all():
        seen |= edges[seen].any(axis=0)
        assert seen.sum() > sizes[-1]
        sizes.append(int(seen.sum()))
    return sizes
i,j = np.array(f.pairs).T
coeff = R[i[:,None],i]*R[j[:,None],j] + R[j[:,None],i]*R[i[:,None],j]
print("Coordinate support graph:", connected_steps(R != 0))
assert connected_steps(coeff % 3 != 0) == [1,99,276]
print("Off-diagonal support graph:", connected_steps(coeff % 3 != 0))
