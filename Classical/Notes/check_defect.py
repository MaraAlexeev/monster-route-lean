# SPDX-License-Identifier: Apache-2.0
"""Finite checks for DefectTest.md. These do not construct a VOA."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

# EMS row two of the fourfold twist. The carry in the dual label is 2t.
for t, expected in [(0, {1: 3, 3: 1}), (2, {0: 0, 2: 2})]:
    assert {j: (-j - 2*t) % 4 for j in range(4)
            if (2*j + t) % 4 == 2} == expected

# The anomalous lift. Columns are distinct in a fixed unit row and
# the only possible unit-row poles cost one when all residues equal one.
units = [1, 2, 4, 5, 7, 8]
for t in (1, 2):
    survivors = set()
    for a in units:
        columns = [j for j in range(9) if (j-t*a) % 3 == 0]
        assert len(columns) == 3
        for j in columns:
            k = -a*j % 9
            r = pow(a, -1, 9)
            assert k and (-r*k) % 9 == j
            if k == 1:
                survivors.add((a, j))
    assert len(survivors) == (0 if t == 1 else 6)
    if t == 2:
        for r in units:
            assert sum(d for a, j in survivors for d in range(1, 10)
                       if -r*d % 9 == j and d*(r*a % 9) == 1) == 1

# Exhaust all ternary quadratic forms on a 3-space.
space = list(product(range(3), repeat=3))
terms = list(combinations_with_replacement(range(3), 2))
counts = Counter()
for co in product(range(3), repeat=6):
    values = [sum(c*x[i]*x[j] for c, (i, j) in zip(co, terms)) % 3
              for x in space]
    if 1 in values:
        continue
    zeroes = {x for x, v in zip(space, values) if v == 0}
    counts[len(zeroes)] += 1
    for x in zeroes:
        assert all(tuple((a+b) % 3 for a, b in zip(x, y)) in zeroes
                   for y in zeroes)
assert counts == {27: 1, 9: 13}

# Exact charges on the norm-18 circle for all pairings modulo one.
for residue in range(9):
    m = -residue % 9
    assert [k for k in range(9) if (m + 2*k + m) % 18 == 0] == [residue]
    if (3*residue) % 9 == 0:
        assert m % 3 == 0

# Rank two survives all choices of a maximal isotropic subgroup.
def norm(v):
    return -sum(x*x for x in v) % 3

def add(x, y, a=1, b=1):
    return tuple((a*i + b*j) % 3 for i, j in zip(x, y))

marks = {x for x in product(range(3), repeat=4) if sum(map(bool, x)) == 1}
assert len(marks) == 8 and all(norm(x) == 2 for x in marks)
assert all(norm(add(x, y, 1, -1)) for x, y in combinations(marks, 2))
zeroes = [x for x in product(range(3), repeat=4) if norm(x) == 0]
planes = set()
for x, y in combinations(zeroes, 2):
    plane = frozenset(add(x, y, i, j) for i, j in product(range(3), repeat=2))
    if len(plane) == 9 and not any(map(norm, plane)):
        planes.add(plane)
assert len(planes) == 8
assert any((1, 1, 1, 0) in p and (1, -1 % 3, 0, 1) in p for p in planes)
for plane in planes:
    assert len({add(m, h) for m in marks for h in plane} - set(plane)) == 72
print("Order four and anomalous lift passed. Ternary forms by zero count", dict(counts))
print("Rank-two test passed on all", len(planes), "isotropic planes.")
