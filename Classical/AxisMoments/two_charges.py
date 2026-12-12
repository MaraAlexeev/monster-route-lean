# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic for TwoCharges.md. Run with Python 3, assertions enabled."""
from fractions import Fraction as F
from math import gcd
from functools import reduce

import mixed_maximum as mixed


def rank(rows):
    a = [[F(u) for u in row] for row in rows]
    j = 0
    for k in range(len(a[0])):
        i = next((i for i in range(j, len(a)) if a[i][k]), None)
        if i is None:
            continue
        a[j], a[i] = a[i], a[j]
        a[j] = [x/a[j][k] for x in a[j]]
        for i in range(j + 1, len(a)):
            a[i] = [x - a[i][k]*y for x, y in zip(a[i], a[j])]
        j += 1
    return j


def dot(row, x):
    return sum(a*b for a, b in zip(row, x))


def weight(m, r, s):
    return F(((m + 1)*r - m*s)**2 - 1, 4*m*(m + 1))


def check_labels(m):
    labels = {}
    for r in range(1, m):
        for s in range(1, r + 1):
            h = weight(m, r, s)
            shift = weight(m, m-r, s) - h
            assert shift == F((m-2*r)*(m+1-2*s), 4)
            even = ((m+1)*r - m*s) % 2 == 1
            assert shift.denominator == (1 if even else 2)
            assert (((m+1)*(m-r) - m*s) % 2 == 1) == even
            if even and h <= 2:
                labels[h] = (r, s)
    return labels


def multiplicities(m, nodes, dims):
    # Remove both stresses. Vandermonde rows are powers zero through five.
    assert set(nodes) == set(check_labels(m))
    rows = [[h**j for h in nodes] for j in range(6)]
    assert rank(rows) == min(6, len(nodes))
    charge = 1 - F(6, m*(m+1))
    assert [dot(row, dims) for row in rows] == mixed.moments(charge)[:6]
    if m == 6:
        v = [6006, -77, -1848, -11440, 15, 792, 6552]
        assert reduce(gcd, map(abs, v)) == 1
        assert all(dot(row, v) == 0 for row in rows)
        assert dims[4] == 0 and v[4] > 0 and 0 < dims[1] < -v[1]
    print("m =", m, "transverse counts", dims)


def block_masses(nodes, dims):
    # (3,1) times (r,s) has labels (j,s), with the Kac identification.
    h = F(4, 3)
    labels = check_labels(6)
    pairs = set()
    for v, size in zip(nodes, dims):
        if size == 0:
            continue
        r, s = labels[v]
        for j in range(abs(3-r)+1, min(r+2, 8-r)+1, 2):
            u = weight(6, j, s)
            if u in nodes and dims[nodes.index(u)]:
                pairs.add(tuple(sorted((u, v))))
    p, q, r, s = F(1, 7), F(10, 21), F(5, 7), F(1, 21)
    blocks = [(0, h), (h, h), (p, q), (q, q), (r, s), (s, s)]
    assert {tuple(sorted(b)) for b in blocks} == pairs
    masses = [F(10, 9), F(400, 81), F(9568, 9), F(29900, 27),
              F(7820, 27), F(64124, 81)]

    def matrix(shift):
        return [[sum((a-shift)**i * (b-shift)**j for a, b in {(u, v), (v, u)})
                 for u, v in blocks] for i, j in mixed.powers]

    full = [4620, F(10260, 7), F(308180, 441), F(197636, 441),
            F(3708988, 9261), F(2042204, 9261)]
    assert rank(matrix(0)) == 6
    assert rank([[u**j for u, v in blocks if u == v] for j in range(3)]) == 3
    for row, y, (i, j) in zip(matrix(0), full, mixed.powers):
        assert dot(row, masses) + (2**i*h**j + h**i*2**j)*F(112, 27) == y

    # Check independently via the ordered traces on the primary space.
    shift = F(1, 14)
    mixed.n = F(3, 7) - 12*F(1, 28)**2
    mixed.b = 2 - 2*shift
    assert (mixed.n, mixed.b) == (F(81, 196), F(13, 7))
    reduced = masses.copy()
    reduced[0] -= (2-h)**2/(12-F(3, 7))
    assert [dot(row, reduced) for row in matrix(shift)] == mixed.rhs(h - shift)
    print("Six ordered blocks", *masses)
    return masses[:2]


def trial(lam, internal):
    h, pp = F(4, 3), F(3, 7)
    # Write the E-component as sqrt(2) t x and its cubic as sqrt(2) k.
    k = F(10, 9)
    assert internal == 4*k*k and lam == F(10, 9)
    a, b, t = F(7, 16), F(3, 32), F(9, 32)
    norm = pp*a*a + lam*b*b + 2*t*t
    lower = (2*pp*a**3 + 3*lam**2*b**3 +
             6*t*t*(a*h+b*lam) + 4*k*t**3)
    assert (norm, lower) == (F(1, 4), F(1, 2))
    assert 2*a*a + 2*t*t*h/pp == 2*a
    assert 2*(a*h + b*lam) + 2*k*t == 2
    cc = (2*b - 2*t*t)/(b*b)
    assert cc == F(10, 3)
    assert 2*lam*(2/cc)**2 == F(4, 5)
    # The other two maxima of a nonzero harmonic cubic on the circle.
    assert norm - 3*t*t == F(13, 1024)
    print("Trial norm squared", norm, "cubic bound", lower, "new charge", 2*lam*(2/cc)**2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    multiplicities(5, [F(0), F(1, 15), F(2, 5), F(2, 3), F(7, 5)],
                   [57477, 129168, 8671, 1566, 0])
    energies = [F(0), F(4, 3), F(10, 21), F(1, 21), F(12, 7), F(5, 7), F(1, 7)]
    counts = [35972, 2, 7176, 123556, 0, 782, 29394]
    multiplicities(6, energies, counts)
    trial(*block_masses(energies, counts))
