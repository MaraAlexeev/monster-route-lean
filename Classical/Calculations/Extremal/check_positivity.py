# SPDX-License-Identifier: Apache-2.0
"""Exact polynomial checks for Positivity.md. Python standard library only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import comb, prod


BASES = {
    2: ((2,),),
    4: ((4,), (2, 2)),
    6: ((6,), (4, 2), (3, 3), (2, 2, 2)),
}


@lru_cache(None)
def vacuum(c, word):
    """Evaluate (1, L_i ... L_j 1) by sorting adjacent modes."""
    if not word:
        return 1
    if word[0] <= 0 or word[-1] >= 0:
        return 0
    for i, (a, b) in enumerate(zip(word, word[1:])):
        if a > b:
            def replacement(pair):
                return vacuum(c, word[:i] + pair + word[i + 2:])
            result = replacement((b, a)) + (a - b) * replacement((a + b,))
            if a + b == 0:
                result += c * Q(a**3 - a, 12) * replacement(())
            return result
    raise AssertionError("A positive first mode and negative last mode require an inversion")


def gram(c, k):
    return [[vacuum(c, p[::-1] + tuple(-j for j in q))
             for q in BASES[k]] for p in BASES[k]]


def det(matrix):
    return sum(
        (-1)**sum(i > j for a, i in enumerate(p) for j in p[a + 1:])
        * prod(row[j] for row, j in zip(matrix, p))
        for p in permutations(range(len(matrix)))
    )


def ward(p):
    return prod(sum(p[i:]) + n - 2 for i, n in enumerate(p))


def highest(p, h):
    return prod((n - 1) * h + sum(p[i + 1:]) for i, n in enumerate(p))


def D(c):
    return (2*c - 1) * (5*c + 22) * (7*c + 68)


def scaled(c, k):
    """Vacuum coefficients multiplied by cD/d. No division at special c."""
    if k == 2:
        return (4*D(c),)
    if k == 4:
        common = (2*c - 1)*(7*c + 68)
        return (6*c*common, 44*common)
    return (40*c**3 + 280*c**2 - 1824*c, 368*c**2 + 1708*c - 2992,
            155*c**2 + 1364*c, 992*c)


def check():
    assert [ward(p) for p in BASES[6]] == [10, 16, 28, 48]
    # Every Gram entry has degree <= 3. A 4 by 4 determinant has degree
    # <= 12. The other identities have degree <= 6 in c and <= 3 in h.
    for c in range(13):
        assert gram(c, 6) == [
            [Q(35*c, 2), 5*c, 18*c, 24*c],
            [5*c, Q(c*(5*c+16), 2), 14*c, Q(c*(9*c+48), 2)],
            [18*c, 14*c, c*(8*c+36), 30*c],
            [24*c, Q(c*(9*c+48), 2), 30*c, Q(3*c*(c+8)*(c+16), 4)],
        ]
        determinants = {
            2: Q(c, 2),
            4: Q(c*c, 2)*(5*c + 22),
            6: Q(3*c**4, 4)*(5*c + 22)*D(c),
        }
        for k, basis in BASES.items():
            matrix = gram(c, k)
            assert det(matrix) == determinants[k]
            for p, row in zip(basis, matrix):
                assert sum(a*b for a, b in zip(row, scaled(c, k))) == c*D(c)*ward(p)
        assert sum(ward(p)*a for p, a in zip(BASES[4], (6*c, 44))) == 36*c+352
        assert 4*(44-c) - (2*c+8)*(5*c+22) == -c*(10*c+88)
        for h in range(4):
            def f(k):
                return sum(highest(p, h)*a for p, a in zip(BASES[k], scaled(c, k)))
            x = h - 2
            q = 248*x*x + 31*(28-c)*x + c*c - 55*c + 748
            assert f(6) - 3*f(4) + 2*f(2) == 4*c*h*q
            assert (55+31*x)**2 - 4*(748+868*x+248*x*x) == 33-62*x-31*x*x
    print("Polynomial identities passed by exact interpolation, including all Gram systems.")

    c = Q(1, 2)
    matrix = gram(c, 6)
    assert det(matrix) == 0
    assert det([row[:-1] + [ward(p)] for row, p in zip(matrix, BASES[6])]) == Q(4557, 4)
    print("The singular c=1/2 system is inconsistent for d>0.")

    # At t >= 4 both binomial terms are polynomial of degree <= 2.
    def coefficient(n, t):
        return (comb(t+n-3, n-4) + (comb(t-2, n-4) if t >= n-2 else 0)
                + int(t == 1))
    for t in range(7):
        assert coefficient(6, t) - 3*coefficient(4, t) == t*t
    assert D(24) == 2*196883*(24*24-55*24+748)
    for h in range(4):
        x = h - 2
        assert 4*196883*h*(248*x*x + 124*x + 4) == D(24)*2*h*(62*h*h-217*h+187)
    print("Mode coefficients and the charge-24 specialization passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
