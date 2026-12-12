# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic for the charge-one, quartic and shared-frame notes. Python 3."""
from fractions import Fraction as F
from itertools import product
from math import comb
from flat_directions import gram, ward, solve, ordinary, second
from mixed_maximum import moments, dot, lagrange


def triple():
    # [L_n, J_j] = (3(n+1) - j) J_(n+j). Top coefficient a=1.
    def factor(n, j):
        return 3*(n+1)-j

    one = F(1)
    first = factor(1, 2)/gram(one, (1,), (1,))
    assert first == 2
    terms = [(2,), (1, 1)]
    system = [[gram(one, v, u) for u in terms] for v in terms]
    rhs = [factor(2, 1), factor(1, 1)*factor(1, 2)]
    coeff = solve(system, rhs)
    assert coeff == [F(-4, 3), F(7, 3)]
    extra = [comb(3, i)-comb(2, i) for i in range(4)]
    entries = [0, dot(coeff, [ward(one, w, one, one) for w in terms]),
               first*ward(one, (1,), one, one), 1]
    relation = [-dot(extra, entries), -1-first*ward(one, (1,), one, one), 1]
    assert relation == [1, 1, 1]
    choices = [t for t in product([3, -6], repeat=3) if sum(t) == 0]
    assert len(choices) == 3 and all(t.count(-6) == 1 for t in choices)
    print("J descendants and eigenvalue sum checked. Allowed triples:", choices)


def counts():
    m = moments(F(1))[:5]
    m[0] += 1  # restore the stress at zero, excluding the h=2 line of e
    roots = [F(0), F(1, 16), F(1, 4), F(9, 16), F(1)]
    sizes = [dot(m, lagrange(roots, t)) for t in roots]
    assert sizes == [33166, 141312, 16192, 6144, 69]
    assert [sum(n*t**k for n, t in zip(sizes, roots)) for k in range(5)] == m
    assert sizes[-1]/6 == F(23, 2)
    print("Five-value spectrum:", *sizes)
    special = [F(1), F(1, 16), F(9, 16)]
    rows = [[t**k*(second(t)-ordinary(t)) for t in special] for k in range(3)]
    n = solve(rows, [m[k+1]-4*m[k+2] for k in range(3)])
    assert n == [23, 94208, 4096]
    assert ordinary(F(1)) == 3 and second(F(1)) == -6
    mixed = F(2, 3) + 2*second(F(1))**2/54
    assert mixed == 2 and n[0]/mixed == F(23, 2)
    print("Exceptional multiplicities:", *n, "  Complementary squared norm:", n[0]/mixed)


def quartic():
    # Additional descendant from the energy-one product. L1 and L2 pairings
    # against D^2 d and L_-2 d with unit d.
    basis = [(2,), (1, 1)]
    system = [[gram(F(1), v, u) for u in basis] for v in basis]
    coeff = solve(system, [F(2), F(2)])
    assert coeff == [F(2, 3), F(-1, 6)] and 2*sum(coeff) == 1
    # Coefficients of 1, C, b, t, u, norm(m)^2, q, ell in R(-1) through R(2).
    rows = [[-4, -2, 0, 0, 2, 0, 1, -2], [0, 0, 4, -2, 0, 0, 0, 0],
            [0, 0, 12, 0, 0, 0, 1, 0], [0, 0, 26, 4, 1, 12, 6, 0]]
    weights = [-1, 4, -5, 2]
    assert [sum(w*comb(i, k) for i, w in enumerate(weights)) for k in range(4)] == [0, 0, 1, 2]
    rhs = [4, 14, 0, 0, 0, 0, 0, 5]
    assert [dot(weights, col)-b for col, b in zip(zip(*rows), rhs)] == [0, -12, 8, 0, 0, 24, 6, -3]
    # Check the two homogenized quadratic formulas on all basis pairs.
    for labels in ([F(1), F(-1, 2)], [F(1), F(1), F(1)]):
        for i, j in product(range(len(labels)), repeat=2):
            if len(labels) == 2:
                assert 4*labels[i]*labels[j] == (3*(i == 0)-1)*(3*(j == 0)-1)
            else:
                inner = F(1) if i == j else F(-1, 2)
                assert 4*inner == 6*(i == j)-2
    print("Mixed formula and the one-space and three-space quartics passed")


def frames():
    total = 196884 - 300
    # Remove the energy-two stress and the 23 matrix tangents.
    m = moments(F(1))[:6]
    m[0] = total
    for i in range(1, 6):
        m[i] -= 23
    assert m[:4] == [196584, 16382, 3554, 1427]
    assert dot(m, [F(9, 256), F(-169, 256), F(13, 8), -1]) == F(56925, 128)
    # Remove the extra line z. In particular the energy-one multiplicity
    # is determined from the fifth moment, not set to zero as an input.
    rhs = [a-2**i for i, a in enumerate(m)]
    roots = [F(0), F(1, 16), F(1, 8), F(1, 2), F(9, 16), F(1)]
    counts = [dot(rhs, lagrange(roots, t)) for t in roots]
    assert counts == [46575, 94208, 47104, 4600, 4096, 0]
    assert [sum(n*h**k for n, h in zip(counts, roots)) for k in range(6)] == rhs
    scalar = F(12, 24*26)
    moving = (F(9, 16)**2 + 23*F(1, 16)**2)/24
    lines = (m[2]-total*moving)/(scalar-moving)
    meetings = lines*counts[0]/(2*comb(24, 2))
    assert lines == 98280 and meetings == 8292375
    assert 24+3*comb(24, 2) == 852
    assert 2*(1-2*F(1, 8))**2 == F(9, 8) not in roots
    for a, b, c in product([-1, 1], repeat=3):
        # determinant of the unit Gram with off-diagonal a, -b, c
        assert (1 - a*a - b*b - c*c - 2*a*b*c >= 0) == (a*b*c == -1)
    # The moving part contains one high coordinate per 24-space worth of
    # dimensions. The rank is constant on the connected sphere of coordinates.
    high = (total-lines)/24
    low = high*23
    assert (high, low) == (counts[4], counts[1]) == (4096, 94208)
    assert counts[0]+counts[2]+counts[3]+1 == lines
    assert [2*v*v for v in [F(0), F(1, 4), F(1, 2)]] == [roots[i] for i in (0, 2, 3)]
    second_sum, fourth_sum = [2**k*(m[k]-high*F(9, 16)**k-low*F(1, 16)**k)
                              for k in (1, 2)]
    assert (second_sum, fourth_sum) == (16380, 7560)
    assert second_sum/fourth_sum == F(13, 6) > 2
    assert 69-23 == 2*23
    assert 6144-high == 2048
    odd = 24*2*(6144-high)
    even_pairs = 4*comb(24, 2)
    assert 2*lines-even_pairs-odd == 97152 == 759*128
    assert 2*(6144-high) == 2**12
    print("Even pairs, octad vectors, odd vectors:", even_pairs, 97152, odd)
    print("Common lines:", lines, " Orthogonal partners:", counts[0], " Frames:", meetings)


def pairs():
    # Frame w,t,s. The two momenta are sqrt(2)(w+t), sqrt(2)(w-t).
    # Entries are the three diagonals, wt, ws, ts and the normalized sum
    # and difference of the two momentum states. All coefficients are rational.
    def state(*a):
        return tuple(map(F, a))

    def multiply(x, y):
        def parts(v):
            a, b, c, l, m, n, u, r = v
            return [[a, l, m], [l, b, n], [m, n, c]], u, r
        A, u, r = parts(x)
        B, v, s = parts(y)
        M = [[dot(row, col)+dot(row2, col2)
              for col, col2 in zip(B, A)] for row, row2 in zip(A, B)]
        for i in [0, 1]:
            M[i][i] += 2*(u*v+r*s)
        M[0][1] += 2*(u*s+r*v)
        a, b = A[0][0]+A[1][1], B[0][0]+B[1][1]
        return state(M[0][0], M[1][1], M[2][2], M[0][1], M[0][2], M[1][2],
                     a*v+b*u+2*(A[0][1]*s+B[0][1]*r),
                     a*s+b*r+2*(A[0][1]*v+B[0][1]*u))

    def scale(k, x):
        return tuple(k*a for a in x)

    def inner(x, y):
        return dot(x[:3], y[:3])/2 + dot(x[3:], y[3:])

    basis = [state(*(i == j for i in range(8))) for j in range(8)]
    p, t, s, yw, x, z, ym, _ = basis
    for i, j, k in product(basis, repeat=3):
        assert inner(multiply(i, j), k) == inner(i, multiply(j, k))
    xx = multiply(x, x)
    assert multiply(yw, yw) == multiply(ym, ym)
    for y, expected in [(yw, z), (ym, state(*([0]*8)))]:
        yy = multiply(y, y)
        assert inner(x, x) == inner(y, y) == 1
        assert multiply(xx, xx) == scale(4, xx)
        assert multiply(yy, yy) == scale(4, yy)
        assert multiply(xx, y) == scale(2, y)
        assert multiply(yy, x) == scale(2, x)
        assert multiply(x, y) == expected
        assert multiply(xx, yy) == scale(8, p)
        assert multiply(p, yy) == multiply(p, xx) == scale(4, p)
        assert multiply(p, x) == x and inner(xx, xx) == 4
        print("Same squares. Product squared norm:", inner(expected, expected))
    # The three different 23-spaces each supply one of these directions.
    for a, b, c in [(yw, ym, basis[7]), (ym, basis[7], yw), (basis[7], yw, ym)]:
        assert multiply(a, b) == scale(2, c)
        assert multiply(a, a) == multiply(yw, yw)
    # Orthogonal planes with weights r and 1-r. Each identity is quadratic
    # in the weights and the two stresses have norm one.
    for r in (F(0), F(1, 2), F(99, 100), F(1)):
        w = [2*r, 2*(1-r)]
        square = [2*a*a for a in w]
        assert dot(w, w) == 4*(r*r + (1-r)**2)
        assert (square == [4*a for a in w]) == (r in (0, 1))
        assert (square == [2*a for a in w]) == (r == F(1, 2))
    for i, j in product([p, t, s, x, ym], repeat=2):
        assert all(multiply(i, j)[k] == 0 for k in [3, 5, 7])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    triple()
    counts()
    quartic()
    frames()
    pairs()
