# AI-generated · Original model unverified · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra
# SPDX-License-Identifier: Apache-2.0
"""Five-dot counterexample, December 29, 2026. Run python3 -B escape.py, Python 3.10+.
Requires the original appd.py in this directory.
All signs are on marked rays. No Monster action or other relations are assumed.
"""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Please enable assertions")

with redirect_stdout(StringIO()):
    import appd as a

def sextet(t):
    return tuple(sorted((t, *a.through[t])))

def split(h):
    p = h & a.O
    C = sextet(p)
    assert (a.O ^ p) in C and (h ^ p) in C
    return C

def row(B, b):
    assert b in B
    return (b,) + tuple(c for c in B if c != b)

def diagonal(h, C):
    p, q = [b for b in C if b & h == b]
    assert p ^ q == h
    return [row(C, p), row(C, q)]

# Each test uses the two elementary moves in the sextet splitting the
# diagonal's octad at the boundary of the original eight coordinates.
tests = []
degree = Counter()
for k, B in enumerate(a.charts):
    for b in B[1:]:
        h = B[0] ^ b
        C = split(h)
        tests.append((k, h, C))
        degree.update((C, x) for x in a.maps[k] if x[0] & 1)
assert len(tests) == 4480
assert len({C for _, _, C in tests}) == 35

# If x is flipped in chart k, flip y=h(x) in the auxiliary sextet.
# Degree one says no other test using C contains y. The only affected
# pair of endpoints in this test is {x,y}. This holds simultaneously
# for all vulnerable incidences by addition modulo two.
leaves = set()
for k, h, C in tests:
    for x in a.loose.intersection(a.maps[k]):
        y = a.negate(x, h)
        assert y != x and y in a.maps[k] and y not in a.index
        assert degree[C, y] == 1
        assert (C, y) not in leaves
        leaves.add((C, y))
assert len(leaves) == 44800
print("Distinct auxiliary incidences of degree one:", len(leaves))
print("Independently maskable vulnerable occurrences:", len(leaves)//5)
print("Independent disagreements on shared triangles:", len(a.loose))

# One concrete example. Each sextet D has its own reordering d_D(x) of
# the two sheets at x. Conjugate every one of its six involutions by d_D.
# This preserves every identity involving that sextet alone.
A = a.charts[0]
r = a.ray((2, 2, 2, -2, -2, 2, 2, 2) + (0,)*16)
u = a.move(r, A)
assert u in a.loose
i, j = a.links[u]
assert i == 0
triangle = a.common[i, j]
assert len(triangle) == 3 and all(a.maps[i][v] == a.maps[j][v] for v in triangle)
assert any(a.ray(tuple(s+t for s,t in zip(v,w))) == z or
           a.ray(tuple(s-t for s,t in zip(v,w))) == z
           for v,w,z in [tuple(triangle)])
print("Witness distinguished blocks:", a.names([A[0], a.charts[j][0]]))
reorder = {tuple(sorted(A)): u}
for b in A[1:]:
    h = A[0] ^ b
    assert split(h) not in reorder
    reorder[split(h)] = a.negate(u, h)
assert len(reorder) == 6

def run(x, word):
    bit = 0
    for B in word:
        y = a.move(x, B)
        changed = reorder.get(tuple(sorted(B)))
        bit ^= (x == changed) ^ (y == changed)
        x = y
    return x, bit

roots = list(a.index)
def errors(word):
    bad = []
    for x in roots:
        y, bit = run(x, word)
        assert x == y
        if bit:
            bad.append(x)
    return bad

# Exact signs at each endpoint of every tested square. On E every d_D
# is zero. Each auxiliary pair is the diagonal on rays, conjugated by
# d_C. Since all six choices of the chart move cover the same 120 rays
# and commute on rays with h, these checks apply to every block choice.
checked = 0
for k, h, C in tests:
    chart_flip = reorder.get(tuple(sorted(a.charts[k])))
    aux_flip = reorder.get(C)
    for v in a.maps[k]:
        w = a.negate(v, h)
        assert w in a.maps[k]
        assert not ((v == chart_flip) ^ (w == chart_flip) ^
                    (v == aux_flip) ^ (w == aux_flip))
        checked += 1
assert checked == 537600
print("Passed all 4,480 prescribed squares on", checked, "chart-ray tests.")
print("Same check applies to all six block choices.")

# Independently expand all the elementary moves in the affected chart.
for b in A:
    g = row(A, b)
    for c in A[1:]:
        h = A[0] ^ c
        assert not errors(([g] + diagonal(h, split(h))) * 2)
print("Passed all 30 expanded witness squares on 120 original rays each.")
bad = [v for v in triangle if run(v, [A, a.charts[j]]) == (v, 1)]
assert bad == [u]
print("Shared root triangle changes exactly one sign.")

# A different implementation of the same diagonal. Both of its elementary
# moves are unmodified. The old chart returns but two signs are wrong.
h = A[0] ^ A[1]
other = sextet(a.mask([1, 2, 4, 9]))
assert other not in reorder and a.mask([3, 10, 11, 12]) in other
failure = errors(([A] + diagonal(h, other)) * 2)
assert set(failure) == {r, a.negate(r, h)}
print("FAILED alternate six-move return. Two flipped rays, inner product 31/16.")

# A failing word using only split auxiliaries and A. The three underlying
# diagonals cancel. Only the first uses a modified split sextet.
t = a.mask([2, 3, 6, 7, 9, 10, 13, 14])
s = a.mask([1, 4, 6, 7, 11, 12, 13, 14])
assert h == t ^ s and t in a.octads and s in a.octads
assert split(t) not in reorder and split(s) not in reorder
failure = errors([A] + diagonal(h, split(h)) + diagonal(t, split(t)) +
                 diagonal(s, split(s)) + [A])
assert set(failure) == {r, a.negate(r, h)}
print("FAILED eight-move return using split auxiliaries only. Same two flipped rays.")
print("Different words for a common diagonal need not agree in this model.")
