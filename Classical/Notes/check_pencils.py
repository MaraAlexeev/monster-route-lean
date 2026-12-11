#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact numerical tests for the comparison notes. Python 3.8+, standard library.

These verify inequalities, not the existence or generality of the families,
the divisor pullbacks, or the sewing argument. Positive bounds are controls.
"""
from fractions import Fraction as F
from itertools import product


def pairs(n):
    return n * (n - 1) // 2


def genus_18():
    for g in range(13, 17):
        n = 2 * (g - 11)
        bound = 12 * 12 + 2 * (n - 84)
        assert bound < 0
        print("K3 pencil, genus", g, "upper bound", bound)
    # D = 7H - 2C on the surface of four quadrics.
    h2, hc, c2 = 16, 19, 9
    hd = 7 * h2 - 2 * hc
    d = 7 * hc - 2 * c2
    square = 49 * h2 - 28 * hc + 4 * c2
    assert (hd, d, square) == (74, 115, 288)
    assert 3 * d * d - 4 * hd * d - 12 * square == 2179
    for g, goal in [(17, F(-149958, 13225)), (18, F(-4358, 13225)), (19, F(5834, 529))]:
        s = 2 * (g - 15) - 2
        w = 2 + F(hd, d) + (s - 1) * F(square, d*d)
        slope = (145 - 2 - s*w) / 22
        bound = 264 + 2 * (2 + s*w - 145)
        assert bound == goal and (bound < 0) == (g < 19)
        if g == 18:
            assert slope == F(1747879, 290950)
        print("Genus", g, "moving mark", w, "slope bound", slope, "degree", bound)


def line_test(h, delta, fixed, p, d, cross_cost, survivor=False, extra=0, order=3):
    """Rational moving lines, self-intersection 1 and canonical degree -3.

    p pairs including at most one survivor pair, whose collision order
    is at least 10 rather than 12. extra counts the possible weight-three
    fixed marks at h=6, evaluating the upper bound at M=3.
    """
    psi = 2 - F(3, d)
    branch = F(2*d - 2, d*(d-1))
    cross = pairs(2*p) - p
    return (12*h + 2*fixed + extra + 4*p*psi
            - (8*p - 2*int(survivor))*branch + F(cross_cost*cross, d*d)
            - order*delta)


def genus_19():
    assert 144 + 3 * (10 + 6*(2+F(5, 20)) - 84) == F(-75, 2)
    assert line_test(6, 47, 14, 6, 6, 2, extra=8) == F(-29, 3)
    assert line_test(5, 40, 10, 9, 6, 2) == -2
    assert line_test(4, 34, 14, 8, 5, 2) == F(54, 25)  # failed direct test
    print("Genus 19, tests on normalizations of genera 11, 6, 5 pass.")
    # Read each set from the largest t down. After the first row, an
    # exact order-two cross collision would imply the preceding impossible row.
    tests = [
        (4, 34, 5, 14, 3, [8, 8, 8],
         [F(-46, 25), F(-108, 25), F(-58, 25)]),
        (3, 27, 4, 13, 3, [7, 8, 8, 9, 10, 12],
         [F(-1, 2), -6, -4, -3, F(-7, 4), F(-1, 2)]),
        (2, 20, 4, 10, 4, [10, 11, 11, 12, 12],
         [F(-5, 2), F(-53, 4), F(-45, 4), F(-19, 2), F(-15, 2)]),
    ]
    for h, delta, d, limit, m, counts, expected in tests:
        for i, p in enumerate(counts):
            t = len(counts) - 1 - i
            fixed = 2*(19-h) - t - 2*p
            survivor = i == 0 and h in (2, 3)
            assert 0 <= fixed <= limit
            assert p - int(survivor) <= 19 - h - 2*t
            assert not survivor or t >= 1
            value = line_test(h, delta, fixed, p, d, 2 if i == 0 else 1, survivor, order=m)
            assert value == expected[i] and value < 0, (h, t, value)
            print("Normalization", h, "fusions", t, "fixed", fixed, "pairs", p, "margin", value)


def final_orders():
    # Endpoint charges in the two versions of the merge count.
    for a, b in product(range(1, 37), repeat=2):
        if a*b >= 9:
            assert 2 - F(1, a) - F(1, b) >= F(8, 9)
        for e, f in product(range(3), repeat=2):
            if e >= a or f >= b or e + f > 2:
                continue
            u, v = a + F(e, 2), b + F(f, 2)
            assert (a-e)*(1-1/u) <= a-1
            assert 10-2*a*b-b*e-a*f >= 10-2*u*v
            if u*v >= 5:
                assert 2 - 1/u - 1/v >= F(4, 5)
    budget = 12 + 2*(17*2+3) - 12*6
    assert budget == 14 and 17*F(8, 9) > budget and 17*F(4, 5) > budget-1
    options = [(a, b) for a in (2, 3) for b in range(a, 6)]
    assert len(options) == 7
    print("Remaining possible final orders:", options)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    genus_18()
    genus_19()
    final_orders()
