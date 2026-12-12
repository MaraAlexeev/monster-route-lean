#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact hyperplane tests in BoundaryAudit.md. Python 3.8+, standard library.

Only computes degrees. The test with triple contact fails geometrically.
"""
from fractions import Fraction as Q
from itertools import product


def hyperplane(t):
    # Strict transform through one base point with multiplicity t.
    d = 19 - t
    square, canonical = 16 - t*t, 16 + t
    ramification = square + canonical + 2*d
    psi = 2 + Q(canonical, d)
    same_pair = Q(ramification, d*(d-1))
    return d, psi, same_pair


def degree(r, k, m, M):
    # One fixed pair and r moving pairs, using only elliptic-tail vanishing.
    d, psi, same_pair = hyperplane(0)
    cross = 4 * (r*(r-1)//2) * Q(16, d*d)
    return (22*k - 145*M + 2*M + r*(2*M*psi + (2*M-12*m+k)*same_pair)
            + 2*M*cross)


def six_marks(i, j):
    # Worst weights (2,2,3) and (2,2,3). Each fixed mark has weight 3.
    bound = 12*22 - 2*145 + 6
    denom = 1
    for t in (i, j):
        d, psi, same_pair = hyperplane(t)
        denom *= d
        bound += 4*psi - 5*(same_pair + 2*Q(t, d))
    return bound + 4*2*Q(16, denom)


def main():
    if not __debug__:
        raise SystemExit("Run without -O for the consistency checks.")
    for r, expected in enumerate((Q(-2098, 171), Q(-5942, 3249), Q(10094, 1083)), 1):
        A, B = degree(r, 1, 0, 0), -degree(r, 0, 1, 1)
        bound = degree(r, 12, 2, 2)
        assert degree(r, 12, 2, 3) < bound == expected == 12*A - 2*B
        assert (B/A > 6) == (r <= 2)
        print(f"genus {r+16}: degree {bound}, slope {B/A}")
    for (a, b), expected in zip([(2, 2), (2, 3), (3, 3)],
                                [Q(-1478, 1083), Q(-520, 3249), Q(3394, 3249)]):
        value = (-26 + a + b + 8*(2 + Q(16, 19)) + (a+b-16)*Q(70, 19*18)
                 + Q(128, 19**2))
        assert value == expected
        print(f"six marks {a},{b}: ordinary hyperplanes {value}")
    assert Q(128, 361) > Q(4, 17)
    # Check the quadratic identity on a 3 by 3 grid after clearing d(d-1).
    for h, t in product(range(1, 4), range(3)):
        r, d, K = 4*h-t, 19*h-t, 16*h+t
        R = 16*h*h-t*t+K+2*d
        lhs = -2*d*(d-1) + (4*K-10*t)*(d-1) - 5*R
        assert lhs == 150*h*h - 260*h + 30*h*r + 9*r*(r-1)
        if h == 1:
            assert Q(lhs, d*(d-1)) >= -Q(2, 17)
    for t, expected in enumerate((Q(3394, 3249), Q(50, 81), Q(60, 289), Q(-1, 6))):
        value = six_marks(t, t)
        assert value == expected
        print(f"contact {t},{t}: formal degree {value}")
    assert min((six_marks(i,j), i, j) for i,j in product(range(3), repeat=2)) == (Q(60, 289), 2, 2)


if __name__ == "__main__":
    main()
