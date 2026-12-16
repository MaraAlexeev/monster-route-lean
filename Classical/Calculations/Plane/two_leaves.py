# SPDX-License-Identifier: Apache-2.0
"""Exact checks for TwoLeaves.md with Python 3, no additional packages."""
from itertools import combinations
from functools import reduce
from operator import xor


def f4(a, b):
    # Each input encodes the coefficients of 1 and w with w^2 = w+1.
    t = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return t if t < 4 else t ^ 7


def mul(a, b):
    # A ring element is low + high*epsilon, low and high in F4.
    p, q = a & 3, b & 3
    return f4(p, q) ^ ((f4(p, b >> 2) ^ f4(a >> 2, q)) << 2)


I = range(6)


def matrix(f):
    return tuple(tuple(f(i, j) for j in I) for i in I)


def times(a, b):
    return matrix(lambda i, j: reduce(xor, (mul(a[i][k], b[k][j]) for k in I)))


identity = matrix(lambda i, j: int(i == j))


def scalar(a):
    return a[0][0] & 3 != 0 and a == matrix(lambda i, j: a[0][0] if i == j else 0)


def word(seq):
    return reduce(times, seq, identity)


def diagonal(m):
    return matrix(lambda i, j: m[i] if i == j else 0)


def swap(i):
    places = list(I)
    places[i-1], places[i] = places[i], places[i-1]
    return matrix(lambda k, j: int(places[k] == j))


def main():
    alpha = 5
    lam = mul(2, alpha)
    powers = [1]
    for _ in I:
        powers.append(mul(powers[-1], lam))
    assert powers[-1] == 1 and len(set(powers)) == 6
    inv = powers[5]
    assert mul(alpha, mul(1 ^ lam, 1 ^ inv)) == 1
    x = matrix(lambda i, j: lam if (i, j) == (0, 5) else
               inv if (i, j) == (5, 0) else int(i == j and 0 < i < 5))
    ring = [x] + [swap(i) for i in range(1, 6)]
    z = matrix(lambda i, j: int(i == j) ^ alpha)
    leaves = [word([diagonal([lam]*i + [1]*(6-i)), z,
                    diagonal([inv]*i + [1]*(6-i))]) for i in I]
    for i, leaf in enumerate(leaves):
        assert times(leaf, leaf) == identity
        for j, t in enumerate(ring):
            assert not scalar(times(leaf, t))
            assert word([leaf, t]*(3 if i == j else 2)) == identity
    for i, j in combinations(I, 2):
        a, b = leaves[i], leaves[j]
        assert not scalar(times(a, b))
        assert scalar(word([a, b]*2)) == ((i-j) % 2 == 0)
    nine = ring + leaves[::2]
    edges = {tuple(sorted((i, (i+1) % 6))) for i in I} | {(0,6),(2,7),(4,8)}
    for i, a in enumerate(nine):
        assert not scalar(a) and times(a, a) == identity
        for j in range(i):
            assert not scalar(times(a, nine[j]))
            assert word([a, nine[j]]*(3 if (j, i) in edges else 2)) == identity
    print('All 36 pairs on the triangle with three alternating leaves checked.')
    for direction in (1, -1):
        for start in I:
            r = [ring[(start + direction*k) % 6] for k in I]
            assert scalar(word(r*5))
            w = word([r[t] for t in (0,5,2,1,4,3)]*4)
            assert not scalar(w) and scalar(times(w, w))
    print('All twelve readings close the lap and retain a nontrivial fourth power.')
    end = word([ring[i] for i in (1,2,3,4,5,4,3,2,1)])
    assert [m for m in range(1, 7) if scalar(word([x, end]*m))] == [6]
    # Normalize all possible projective centralizers of the ordinary swaps.
    path_centralizers = [matrix(lambda i, j: int(i == j) ^ b) for b in range(16)]
    assert [b for b, g in enumerate(path_centralizers) if scalar(word([x, g]*2))] == [0]
    assert [b for b, g in enumerate(path_centralizers) if scalar(word([x, g]*3))] == [alpha]
    print('Transfer order six. The only possible projective centralizer of all six switches is trivial.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    main()
