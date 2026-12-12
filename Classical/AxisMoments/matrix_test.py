# SPDX-License-Identifier: Apache-2.0
"""Reproduce MatrixTest.md. Python 3 standard library, run with assertions."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from mixed_maximum import dot, mixed, n, original, powers, r, repaired, rhs, supports

I = range(9)
triples = [w for w in combinations_with_replacement(I, 3) if w[0] or w[1] == w[2]]
A, upper, lower = Q(13858, 3), Q(155, 3), Q(-7, 3)
ell = [0, 0, 4, 0, 0, 4, 1, 0, 0]
# Columns are indexed by powers in mixed_maximum.py. Divide each entry by 1100.
dual = [
    [10890, 222291, 238464, 0, -4219452, 0],
    [0, 0, 0, 0, 0, 0],
    [-4815, -91269, 0, -4860, 1402596, 0],
    [5445, 46008, -823284, 3240, 2117016, -29160],
    [0, 675, 0, 9720, 0, -43740],
    [-25410, -299304, 2587464, 19440, -4234032, -58320],
    [-81675, -1010745, 7644780, 32400, -10585080, -72900],
    [-179685, -2290464, 15877620, 48600, -19053144, -87480],
    [-330330, -4295277, 27991656, 68040, -29638224, -102060],
]


def lower_bound():
    for w in triples:
        slack = sum(ell[i]*ell[j] - dot(dual[i], [r[j]**p*r[k]**q for p, q in powers])/1100
                    for i, j, k in set(permutations(w)))
        assert slack >= 0, (w, slack)
    d = repaired
    bound = sum(d[i]*(dot(dual[i], rhs(r[i]))/1100 + ell[i]**2*r[i]**2/n) for i in I)
    trace = dot(d, ell)
    sq = dot(d, [v*v for v in ell])
    along_x = dot(d, [v*t for v, t in zip(ell, r)])
    free = upper*sq+(A-upper)*trace**2/196883+(899-upper)*along_x**2/(A*n)
    bias = A*(bound-free)/(899-upper)
    assert bound > 935123 and free < 713864 and bias > 1206000
    assert trace == 2532 and sq == 9252 and bias > (Q(43, 100)*trace)**2
    print("Lower bound on pairing:", bound)
    print("Upper bound with zero transverse component:", free)
    print("Lower bound on squared transverse length:", bias)


def matrix(W, d):
    return [[sum(W.get(tuple(sorted((i, j, k))), 0) for k in I)
             + (i == j)*d[i]*r[i]**2/n for j in I] for i in I]


def old_tables():
    for d, support, j in [(original, supports[0], 3), (repaired, supports[1], 5)]:
        M = matrix(mixed(d, support), d)
        val = M[6][6]+M[j][j]-2*M[6][j]-lower*(d[6]+d[j])
        assert val < 0
        print("Old table, negative form on P6 - P%d:" % j, val)


# Zero-based indices in 'triples'. Fix the following twelve masses in hundredths.
basis = [0, 1, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 25, 27, 28, 30,
         31, 32, 33, 34, 37, 38, 40, 42, 43, 57, 58, 65, 74, 80, 81, 83, 91,
         94, 97, 107, 115, 121, 125, 127]
extra = {2: 6576861, 5: 1038693, 6: 273225, 21: 1582540, 24: 109695573,
         36: 380186, 44: 4373859, 54: 208619, 63: 233768, 75: 1770836,
         88: 866538, 90: 264359}


def repaired_table():
    indices = basis+list(extra)
    cols = [set(permutations(triples[w])) for w in indices]
    rows = [[sum((r[j]**p*r[k]**q for a, j, k in col if a == i), Q(0))
             for col in cols] for i in I for p, q in powers]
    B = [m*x for i, m in enumerate(repaired) for x in rhs(r[i])]
    fixed = [Q(c, 100) for c in extra.values()]
    size = len(basis)
    T = [row[:size]+[c-dot(row[size:], fixed)] for row, c in zip(rows, B)]
    for k in range(size):
        h = next(i for i in range(k, len(T)) if T[i][k])
        T[h], T[k] = T[k], T[h]
        T[k] = [v/T[k][k] for v in T[k]]
        for i, row in enumerate(T):
            if i != k and row[k]:
                T[i] = [u-row[k]*v for u, v in zip(row, T[k])]
    y = [row[-1] for row in T[:size]]+fixed
    assert len(set(indices)) == 55 and min(y) > 0
    assert [dot(row, y) for row in rows] == B
    return {triples[i]: v for i, v in zip(indices, y)}


def psd(T):
    assert T == list(map(list, zip(*T)))
    while T:
        a = T[0][0]
        assert a >= 0
        if not a:
            assert not any(T[0])
            T = [row[1:] for row in T[1:]]
        else:
            T = [[x-row[0]*y/a for x, y in zip(row[1:], T[0][1:])] for row in T[1:]]


def compression():
    from mixed_maximum import b
    W = repaired_table()
    d = repaired + [1]
    t = r + [b]
    m = sum(d)
    J = range(len(d))
    M = matrix(W, repaired)
    tail = [d[i]*t[i]**2/n for i in J]
    M = [row+[v] for row, v in zip(M, tail)] + [tail]
    assert [sum(row) for row in M] == [A*v for v in d]
    assert [dot(row, t) for row in M] == [899*u*v for u, v in zip(d, t)]
    psd([[M[i][j]-(i == j)*lower*d[i] for j in J] for i in J])
    psd([[899*(i == j)*d[i]+(A-899)*d[i]*d[j]/m-M[i][j] for j in J] for i in J])
    # Also check the projected norm bound on polynomials in F_x of degree <= 4.
    mid = (lower+upper)/2
    rad = (upper-lower)/2
    Z, Y = [], []
    for k in (2, 3, 4):
        v = [a**k for a in t]
        u = dot(v, d)/m
        w = dot(v, [a*c for a, c in zip(t, d)])/(A*n)
        z = [h-u-w*a for h, a in zip(v, t)]
        assert not dot(z, d) and not dot(z, [a*c for a, c in zip(t, d)])
        Z.append(z)
        Y.append([dot(row, z)/c-mid*a for row, c, a in zip(M, d, z)])
    psd([[sum(d[i]*(rad**2*z[i]*v[i]-y[i]*w[i]) for i in J)
          for v, w in zip(Z, Y)] for z, y in zip(Z, Y)])
    print("55 positive triples pass the equations, both spectral bounds and degree-four norm test")


def support_test():
    # A lower bound on ||s_8||^2 from K, and an upper bound from the
    # degree-four polynomial annihilating rows 1, 3, 4, 7 of the partial traces.
    W = repaired_table()
    M = matrix(W, repaired)
    d = repaired
    p = [Q((i-1)*(i-3)*(i-4)*(i-7), 140) for i in I]
    assert p[8] == 1
    left = A*(M[8][8]-upper*d[8]-(A-upper)*d[8]**2/196883)/(899-upper)
    left -= (d[8]*r[8])**2/n
    J = (2, 5, 6)
    coeff = sum(d[i]*p[i]**2 for i in J)

    def mass(i, j):
        return W.get(tuple(sorted((i, i, j))), Q(0))

    assert all(mass(0, j) == 0 for j in (1, 7))
    right = coeff*sum(mass(i, j) for i in J for j in (1, 7))
    right += d[8]*sum(mass(8, j) for j in I if j not in (1, 7))
    assert left > 35329 and coeff < 19 and right == 0
    print("55-triple contradiction, lower and upper bounds on s_8 squared:", left, right)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    old_tables()
    lower_bound()
    compression()
    support_test()
