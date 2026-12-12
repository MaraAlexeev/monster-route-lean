# SPDX-License-Identifier: Apache-2.0
"""Exact checks for EqualDivisions, SixCoordinates, ModeDet and SplitTests.

Run with python3 -B check_moving.py. This checks the finite arithmetic,
matrix identities and example ranks, not the VOA or analytic arguments.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Enable assertions to run the checks.")


def edge(i, j):
    return {(i, j): 1, (j, i): 1}


def add(*terms):
    out = Counter()
    for a in terms:
        out.update(a)
    return {k: v for k, v in out.items() if v}


def scale(a, t):
    return {k: t*v for k, v in a.items() if v*t}


def compose(a, b):
    out = Counter()
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            if j == k:
                out[i, l] += x*y
    return add(out)


def mul(a, b):
    return add(compose(a, b), compose(b, a))


def comm(a, b):
    return add(compose(a, b), scale(compose(b, a), -1))


def norm2(a):
    return Q(sum(v*v for v in a.values()), 2)


def rank(columns):
    pivots = {}
    for row in columns:
        while row:
            key = min(row)
            coeff = row[key]
            if key not in pivots:
                pivots[key] = scale(row, Q(1, coeff))
                break
            row = add(row, scale(pivots[key], -coeff))
    return len(pivots)


def contraction():
    for a, b, d, e in permutations(range(6), 4):
        x, y, z = edge(a, d), edge(a, e), edge(b, d)
        reconnect = add(scale(mul(y, mul(z, x)), -1),
                        scale(mul(z, mul(y, x)), 2))
        assert reconnect == edge(b, e)
    for n in range(1, 9):
        coeff = Counter()
        for perm in permutations(range(n)):
            visited = set()
            cycles = 0
            for i in range(n):
                if i in visited:
                    continue
                cycles += 1
                while i not in visited:
                    visited.add(i)
                    i = perm[i]
            inv = sum(a > b for a, b in combinations(perm, 2))
            coeff[cycles] += (-1)**inv
        for c in [*range(n+1), Q(12, 7), Q(7, 2)]:
            total = sum(v*c**k for k, v in coeff.items())
            assert total == prod(c-j for j in range(n))
        if n == 3:
            assert factorial(n)*sum(v*Q(12, 7)**k for k, v in coeff.items()) == -Q(720, 343)
    print("All 360 reconnections, determinant polynomials through size 8 passed")


def weight_four():
    for m in range(1, 13):
        for c in [*map(Q, range(1, 13)), Q(12, 7), Q(3, 2)]:
            gram = ((4*c+c*c)+(m-1)*2*c)/m
            projections = c*c/(c*c/2)+(6*c)**2/(12*c)
            assert gram-projections == (c+2)*(c-m)/m
            assert (gram >= projections) == (m <= c)
    print("Weight-four bound and factorization passed")


def block(i, j, field, imaginary=False):
    # Off-diagonal block 1 or i in real coordinates. Diagonal gives a projection.
    if field == 1:
        return edge(i, j)
    if imaginary:
        assert i != j
        return add(edge(2*i+1, 2*j), scale(edge(2*i, 2*j+1), -1))
    return add(edge(2*i, 2*j), edge(2*i+1, 2*j+1))


def model(n, field):
    tangents = [block(i, j, field, k)
                for i, j, k in product(range(n), range(n, 2*n), range(field))]
    # On off-diagonal blocks the commutator of same-side multiplications
    # by a projection and a symmetric swap acts by a skew row rotation.
    rotations = [comm(block(0, 0, field), block(0, i, field))
                 for i in range(1, n)]
    dimension = rank(comm(r, x) for r in rotations for x in tangents)
    assert dimension == field*n*n == len(tangents)
    for x in tangents:
        assert norm2(mul(x, x))/norm2(x)**2 == Q(4, field)
    span = rank(mul(x, y) for i, x in enumerate(tangents) for y in tangents[i:])
    assert span == 2*(n + field*n*(n-1)//2)-1
    print("Real block size", n*field, "cell dimension", field,
          "counted directions", dimension, "product rank", span)


def scalar_directions():
    def projection(a, b, d, u, v):
        return (d*u*u - 2*b*u*v + a*v*v)/(a*d - b*b)
    assert projection(Q(20), 12, 40, 4, 6) == Q(49, 41)
    for c in (Q(1), Q(3, 2), Q(2), Q(6), Q(12)):
        g = projection(5*c, 3*c, c*(c+8)/2, 3, 3)
        assert g == 9/(5*c)+72/(5*c*(5*c+22))
        delta = 2*g + 4/(c*c) - 4/c
        assert (2+4/c)/delta == c*(5*c+22)/(22-c)
        if c == 12:
            assert 144**2*delta-144*(2+4/c) == Q(6384, 41)
    print("Scalar-action projection bounds passed")


def two_states():
    # X, Y are unnormalized symmetric units. Dividing them by sqrt(c)
    # yields the normalized test with lambda = 4/c.
    for c in (1, 2, 3, 4):
        def matrix(i, j):
            return add(*(edge(c*i+k, c*j+k) for k in range(c)))
        x, y = matrix(0, 1), matrix(0, 2)
        z = mul(x, y)
        assert norm2(x) == norm2(y) == norm2(z) == c
        assert z == matrix(1, 2) and mul(x, z) == y and mul(y, z) == x
        for u, v in ((x, y), (y, x)):
            w = mul(u, u)
            assert mul(w, w) == scale(w, 4)
            assert mul(w, v) == scale(v, 2)
        e = scale(mul(x, x), Q(1, 2))
        g = scale(mul(y, y), Q(1, 2))
        p = scale(mul(e, g), Q(1, 2))
        assert p == matrix(0, 0)
        assert mul(z, z) == scale(add(e, g, scale(p, -2)), 2)
        assert norm2(mul(x, x))/norm2(x)**2 == Q(4, c)
    print("Two-state recovery for charges 1 to 4 passed")


def mixed():
    # Coordinates in the lattice model have common denominator sqrt(8).
    generator = sum(1 << j for j in (0, 1, 5, 6, 7, 9, 11))
    words = [0]
    for j in range(12):
        words.extend([w ^ (generator << j) for w in words])
    words = [w | ((bin(w).count("1") % 2) << 23) for w in words]
    octads = [w for w in words if bin(w).count("1") == 8]
    assert len(octads) == 759
    columns = []
    selected = [w for w in octads if bin(w & 15).count("1") == 1]
    for w in selected:
        x = {i: 2 for i in range(24) if w >> i & 1}
        labels = [sum(x.get(k, 0) for k in pair)//2 for pair in ((0, 1), (2, 3))]
        assert sum(abs(t) for t in labels) == 1
        columns.append(x)
        for i, j in combinations(x, 2):
            columns.append(add(x, {i: -4, j: -4}))
    print("Octads meeting the first four coordinates once", len(selected))
    assert len(selected) == 320 and rank(columns) == 24
    assert 24*4096 + 300 + 196560//2 == 196884
    assert 300 + 196560//2 == 98580
    print("Mixed kernel calculation uses lines spanning all 24 coordinates")


if __name__ == "__main__":
    contraction()
    weight_four()
    model(12, 1)
    model(11, 1)
    model(6, 2)
    two_states()
    mixed()
    scalar_directions()
