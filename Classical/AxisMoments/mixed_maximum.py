# SPDX-License-Identifier: Apache-2.0
"""Rational certificates for MixedMaximum.md. Python 3 standard library."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import comb


def mul(*args):
    y = [Q(1)]
    for p in args:
        z = [Q(0)] * (len(y) + len(p) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(y):
                z[i+j] += a*b
        y = z
    return y


def lagrange(points, v):
    return mul(*[[-w/(v-w), Q(1)/(v-w)] for w in points if w != v])


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def R(t, a, h, n=2):
    return sum((-1)**j*comb(t-1, j)*comb(t-1, j-1)
               * (h-a)**j * (n-1-h+a)**(t-j) for j in range(1, t))


def moments(c):
    a = c/24
    M = [196882, 2*a*196884-2]
    for t, k in zip([2, 3, 4, 5, 7], [-141444, 73764, -28404, 8244, 324]):
        points = list(map(Q, range(t+1)))
        coef = [sum(R(t, a, v)*lagrange(points, v)[i] for v in points)
                for i in range(t+1)]
        if t == 7:
            assert coef[6] == -(Q(7, 2)+7*a)*coef[7]
            M.append(0)  # arbitrary sixth moment, disappears from test
        M.append((-R(t, a, 0)-R(t, a, 2)-k*R(t, a, 0, 0)-dot(coef, M))/coef[t])
    return M


def bound(c):
    X, Y = [-Q(4, 15), 1], [-Q(3, 5), 1]
    z = Q(5, 2)+7*c/24-Q(26, 15)
    return dot(moments(c), mul([0, 1], [1, -1], [z, -1], X, X, Y, Y))


def peak():
    c = Q(26, 5)
    coefficients = [0, Q(1426334, 16875), Q(395197, 6750), Q(1545601, 54000),
                    Q(7667, 1125), Q(20069, 21600), Q(77, 720), Q(5, 768)]
    for j in range(8):
        assert bound(c+j) == -dot(coefficients, [j**k for k in range(8)])
    roots = [Q(0), Q(4, 15), Q(3, 5), Q(1)]
    M = moments(c)
    mult = [dot(M, lagrange(roots, v)) for v in roots]
    assert mult == [986, Q(1233468, 11), 70876, Q(141752, 11)]
    print("Charge bound and nonintegral equality case passed")


original = [12762, 141701, 14441, 965, 19637, 4175, 1067, 1067, 1067]
repaired = [11150, 149596, 268, 10480, 21172, 292, 292, 3220, 412]
energies = [Q(i, 9) for i in range(9)]
r = [v-Q(1, 6) for v in energies]
powers = [(0, 0), (1, 0), (2, 0), (1, 1), (3, 0), (2, 1)]
n, b = Q(11, 12), Q(5, 3)


def fifth(word, t):
    # 0 denotes x and 1 denotes a unit transverse vector.
    def pair(i, j):
        return [(b, 0), (0, t), (t/n, 0)][i+j]

    def tree(i, j, k, l, m):
        a0, a1 = pair(i, j)
        d0, d1 = pair(l, m)
        return t*(a0*d1+a1*d0) if k else n*b*a0*d0+t*a1*d1

    def metric(i, j, k, l, m):
        return [n, 0, 1][i+j]*[n*b, 0, t, 0][k+l+m]

    def cyclic(i, j, k, l, m):
        return (Q(89, 3)*tree(i, j, k, l, m)+4*tree(i, l, k, j, m)
                -22*tree(i, m, k, j, l)+Q(185, 9)*metric(i, j, k, l, m)
                +Q(10, 3)*metric(i, k, j, l, m))

    return sum(cyclic(*(word[i:]+word[:i])) for i in range(5))


def rhs(t):
    a = Q(496, 3)
    trace = [Q(13858, 3), 899*t, a*(b*t+t*t)-116*t*t+Q(965, 9)*n,
             2*a*t*t-116*b*t+Q(40, 3)*n, fifth([0, 0, 0, 1, 1], t),
             fifth([0, 0, 1, 0, 1], t)]
    return [v-(t*t/n)*(b**p*t**q+t**p*b**q)
            for v, (p, q) in zip(trace, powers)]


# Sparse supports found by linear programming. Solve and verify independently.
supports = [
    [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,20,27,28,30,32,33,34,35,38,
     41,42,44,46,47,48,51,61,79,93,98,99,100,106,108,117,123],
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,23,24,25,27,28,30,31,33,
     34,36,38,41,42,46,48,50,79,82,83,98,102,103,106,107,108]]


def mixed(M, support):
    triples = [s for s in combinations_with_replacement(range(9), 3)
               if s[0] or s[1] == s[2]]
    cols = [set(permutations(triples[w])) for w in support]
    A = [[sum((r[j]**p*r[k]**q for a, j, k in col if a == i), Q(0))
          for col in cols] for i in range(9) for p, q in powers]
    B = [m*x for i, m in enumerate(M) for x in rhs(r[i])]
    matrix = [row+[v] for row, v in zip(A, B)]
    for k in range(len(cols)):
        i = next(i for i in range(k, len(matrix)) if matrix[i][k])
        matrix[k], matrix[i] = matrix[i], matrix[k]
        matrix[k] = [v/matrix[k][k] for v in matrix[k]]
        for j, row in enumerate(matrix):
            if j != k and row[k]:
                matrix[j] = [x-row[k]*y for x, y in zip(row, matrix[k])]
    mass = [row[-1] for row in matrix[:len(cols)]]
    assert min(mass) > 0 and [dot(row, mass) for row in A] == B
    return {triples[w]: v for w, v in zip(support, mass)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    peak()
    a = Q(1, 12)
    for M, support, expected in zip([original, repaired], supports, [Q(32919040, 6561), 0]):
        assert [dot(M, [v**j for v in energies]) for j in range(6)] == moments(Q(2))[:6]
        residual = dot(M, [R(7, a, v) for v in energies])+R(7, a, 0)+R(7, a, 2)+324*R(7, a, 0, 0)
        assert expected == residual
        print("Seventh residual", residual, "positive triples", len(mixed(M, support)))
