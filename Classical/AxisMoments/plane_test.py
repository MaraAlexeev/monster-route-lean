# SPDX-License-Identifier: Apache-2.0
"""Exact counts and small product calculations in PlaneSaddle.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from mixed_maximum import R, dot, lagrange, moments

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def norm(i, j):
    return i*i+i*j+j*j


res = {norm(i, j) % 9 for i, j in product(range(9), repeat=2)}
nodes = sorted({norm(i, j) for i, j in product(range(-3, 4), repeat=2)
                if abs(i+j) <= 3})
assert res == {0, 1, 3, 4, 7} and nodes == [0, 1, 3, 4, 7, 9]
h = [Q(i, 9) for i in nodes]
shell = [Q(65520*2**k, comb(11+k, k)) for k in range(6)]
N = [dot(shell, lagrange(h, a)) for a in h]
assert N == [11022, 37422, 10692, 5346, 972, 66]
osc = [11**2-1, 0, 0, 0, 0, 2*11]
tw = [2*3**6*x for x in (0, 11+comb(12, 2), 0, 11, 2, 0)]
d = [int(a+b+c) for a, b, c in zip(N, osc, tw)]
assert d == [11142, 149688, 10692, 21384, 3888, 88]
assert [dot(d, [t**k for t in h]) for k in range(6)] == moments(Q(2))[:6]
a = Q(1, 12)
assert dot(d, [R(7, a, t) for t in h])+R(7, a, 0)+R(7, a, 2)+324*R(7, a, 0, 0) == 0
print("Multiplicities and seven moment checks passed:", d)

# In the basis (a, w=z+zbar) the Gram matrix is diag(1,6).
# Products are a^2=2a, aw=2w and w^2=12a+2w.
x, y = Q(2, 5), Q(1, 5)
assert (2*x*x+12*y*y, 4*x*y+2*y*y) == (2*x, 2*y)
assert 2*(x*x+6*y*y) == Q(4, 5)
# All ordered momentum triples of sum zero in the two signed orbits.
orbit = ((1, 0), (0, 1), (-1, -1))
signed = orbit+tuple((-i, -j) for i, j in orbit)
zero = [t for t in product(signed, repeat=3) if all(sum(row) == 0 for row in zip(*t))]
assert len(zero) == 12 and all(len(set(t)) == 3 for t in zero)
assert all(set(t) == set(orbit) or set(t).isdisjoint(orbit) for t in zero)
assert Q(len(zero), len(signed)) == 2  # cubic of w/sqrt(6), times sqrt(6)
print("Potts vector and nonzero cubic checked")
