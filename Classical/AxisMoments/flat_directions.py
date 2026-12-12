# SPDX-License-Identifier: Apache-2.0
"""Rational mode and trace checks for the flat-direction argument. Python 3 standard library."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from mixed_maximum import moments


def parts(n, limit, smallest):
    if not n:
        yield ()
    for k in range(min(limit, n), smallest-1, -1):
        for a in parts(n-k, k, smallest):
            yield (k,) + a


@lru_cache(None)
def lower(h, n, word):
    """Apply positive L_n to a word in negative modes at c=1."""
    if n < 0:
        return (((-n,)+word, F(1)),)
    if n == 0:
        return ((word, F(h+sum(word))),)
    if not word or sum(word) < n:
        return ()
    m, tail = word[0], word[1:]
    ans = {}
    for u, a in lower(h, n, tail):
        ans[(m,)+u] = a
    for u, a in lower(h, n-m, tail):
        ans[u] = ans.get(u, 0) + (n+m)*a
    if m == n:
        ans[tail] += F(n**3-n, 12)
    return tuple(ans.items())


@lru_cache(None)
def gram(h, a, b):
    if not a:
        return F(not b)
    return sum((c*gram(h, a[1:], v) for v, c in lower(h, a[0], b)), F(0))


def solve(matrix, rhs):
    """Row reduce a consistent system, setting any free variables to zero."""
    a = [list(map(F, row))+[F(y)] for row, y in zip(matrix, rhs)]
    j, pivots = 0, []
    for i in range(len(a[0])-1):
        k = next((k for k in range(j, len(a)) if a[k][i]), None)
        if k is None:
            continue
        a[j], a[k] = a[k], a[j]
        a[j] = [x/a[j][i] for x in a[j]]
        for k in range(len(a)):
            if j != k and a[k][i]:
                a[k] = [x-a[k][i]*y for x, y in zip(a[k], a[j])]
        pivots.append(i)
        j += 1
    assert all(not any(row) for row in a[j:])
    result = [F(0)]*(len(a[0])-1)
    for j, i in enumerate(pivots):
        result[i] = a[j][-1]
    return result


def ward(h, word, left, right):
    """Insertion of a descendant between primary states of energies left, right."""
    value, level = F(1), h
    for n in reversed(word):
        value *= (-1)**n * (level+n*right-left)
        level += n
    return value


@lru_cache(None)
def channel(h, r):
    """Component at weight r of J_(7-r) J, per unit primary coefficient."""
    if r < h:
        return ()
    basis = list(parts(r-h, r-h, 2 if h == 0 else 1))
    if not basis:
        return ()
    rhs = []
    for a in basis:
        level, value = r, F(1)
        for n in a:
            value *= level+3*n-4
            level -= n
        rhs.append(value)
    matrix = [[gram(h, a, b) for b in basis] for a in basis]
    return tuple(zip(basis, solve(matrix, rhs)))


def evaluate(h, top, x):
    return sum(comb(4, j)*v*ward(h, a, x, x) for j in range(5)
               for a, v in channel(h, top-j))


def nulls():
    for h, n, vector in [(1, 3, [2, -4, 1]), (4, 5, [208, -156, -128, 54, 64, -20, 1])]:
        basis = list(parts(n, n, 1))
        assert len(vector) == len(basis)
        for a in basis:
            assert sum(c*gram(h, a, b) for c, b in zip(vector, basis)) == 0
        for left in range(n+1):
            for right in range(n+1):
                q = left-right
                poly = q*((q-1)**2-4*right)
                if h == 4:
                    poly *= (q-4)**2-16*right
                assert sum(c*ward(h, b, left, right) for c, b in zip(vector, basis)) == poly
    print("Charge-one nulls and selection polynomials passed")


def mixed():
    vac = [(4,), (2, 2)]
    coeff = solve([[gram(0, a, b) for b in vac] for a in vac], [3, 3])
    assert coeff == [F(1, 3), F(4, 9)] and 3*sum(coeff) == F(7, 3)
    # Columns of 1, C, b, t, u, norm(m)^2. Eliminate the two unknown modes.
    weights = [-1, 4, -5, 2]
    assert [sum(w*comb(i, k) for i, w in enumerate(weights)) for k in range(4)] == [0, 0, 1, 2]
    rows = [[-4, -2, 0, 0, 2, 0], [0, 0, 4, -2, 0, 0],
            [0, 0, 12, 0, 0, 0], [0, 0, 26, 4, 1, 12]]
    lhs = [sum(a*b for a, b in zip(col, weights)) for col in zip(*rows)]
    assert lhs == [4, 2, 8, 0, 0, 24]
    assert [x-y for x, y in zip(lhs, [4, 14, 0, 0, 0, 0])] == [0, -12, 8, 0, 0, 24]
    print("Mixed coefficient elimination passed")


def ordinary(h):
    return 4*h*h-h


def second(h):
    return F(-908*h*h+515*h-27, 70)


def quartic():
    # Each descendant of total grade at most ten has degree at most five.
    for h in range(6):
        a, b = ordinary(h), second(h)
        s = (h-1)*(h-F(1, 16))*(h-F(9, 16))
        assert 54*evaluate(0, 8, h) == -a*b
        assert -60*evaluate(4, 8, h) == a+b
        assert 54*evaluate(0, 10, h) == 60*F(256, 7875)*s*a
        assert evaluate(4, 10, h) == F(256, 7875)*s
    print("All four weight-four operator polynomials passed")


def traces():
    M = moments(F(1))[:5]
    M[0] += 1  # restore the complementary stress of energy zero
    assert M == [196883, 16405, 3577, 1450, F(1499, 2)]
    assert M[4] - F(7, 8)*M[3] + F(49, 256)*M[2] - F(9, 1024)*M[1] == 69*F(315, 1024)
    exceptional = [F(1), F(1, 16), F(9, 16)]
    def difference(h):
        return second(h) - ordinary(h)
    assert [difference(h) for h in exceptional] == [-9, F(9, 128), F(-135, 128)]
    system = [[h**k*difference(h) for h in exceptional] for k in range(3)]
    rhs = [M[k+1]-4*M[k+2] for k in range(3)]
    counts = solve(system, rhs)
    assert counts == [23, 94208, 4096]
    print("Exceptional multiplicities:", *(int(n) for n in counts))

    assert 7*F(3, 2) <= F(23, 2) < 8*F(3, 2)
    for p in [F(1, 2), F(1)]:
        low = (1-p)**2/4
        assert 2*low + p*(p-1)/2 == 0
        assert 24*low+p == (2 if p == F(1, 2) else 1)
    cap = F(9, 16)**2+23*F(1, 16)**2
    assert cap == F(13, 32) > F(1, 6)
    assert 24*(M[2]-23) > (196884-300)*cap
    print("Matrix trace deficit:", 24*(M[2]-23) - (196884-300)*cap)


def example():
    # Tetrahedral signs and cyclic permutations. Average character on the
    # weight-two space, including the last two signed coordinates.
    from itertools import product
    chars = []
    for i in range(3):
        for signs in product((-1, 1), repeat=3):
            if signs[0]*signs[1]*signs[2] != 1:
                continue
            tr = sum(signs) if i == 0 else 0
            tr2 = 3 if i == 0 else 0
            # Last two have already been averaged to just their stress.
            chars.append(1 + tr + 7*tr + ((7*tr)**2+7*tr2)//2 + 7*tr**2 + 1)
    assert len(chars) == 12 and sum(chars) == 37*12
    assert min(a+3*r+2*s for a, r, s in product(range(2), range(8), range(2))
               if (a, r, s) != (0, 0, 0)) == 1
    print("Example: fixed weight-two dimension", sum(chars)//12)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    nulls()
    mixed()
    quartic()
    traces()
    example()
