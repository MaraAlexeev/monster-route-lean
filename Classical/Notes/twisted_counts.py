# SPDX-License-Identifier: Apache-2.0
"""Checks for TwoTwistedSpectra and TestingTheMonster. Standard library, 3.8+.
These are arithmetic and synthetic calibration data, not lab measurements.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, exp, pi
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "AxisMoments"))
from square_zero import extend, weight


def geometry():
    assert 24 + 3**2 > 32
    # Every entry has size <= 8 by Cauchy, and is 1 modulo 4.
    domain = [n for n in range(-8, 9) if n % 4 == 1]
    rows = Counter(sum(r) for r in product(domain, repeat=9)
                   if sum(x*x for x in r) <= 64
                   and all(abs(a+b) == 2 for a, b in combinations(r, 2)))
    assert rows == {5: 9, 9: 1}
    assert 25*min(rows)**2 == 625 > 64*9 == 576
    print('25 by 9 bound: allowed row sums', dict(rows), 'give 625 > 576.')

    words = {extend(i) for i in range(4096)}
    triple = 7
    lines = [x ^ triple for x in words if weight(x) == 8 and x & triple == triple]
    assert len(lines) == 21
    X = [[8*int(i == j) for j in range(24)] for i in range(24)]
    Y = [[5 if j == i else -3 if j < 3 else 1 for j in range(24)]
         for i in range(3)]
    Y += [[-3 if (w >> j) & 1 else 1 for j in range(24)] for w in lines]

    def leech(v):  # Coordinates before the division by sqrt(8).
        t = v[0] % 2
        label = sum(1 << i for i, a in enumerate(v) if a % 4 == t+2)
        return all(x % 2 == t for x in v) and sum(v) % 8 == 4*t and label in words

    def dot(r, s):
        return sum(x*y for x, y in zip(r, s))

    for frame in (X, Y):
        assert all(leech(v) and dot(v, v) == 64 for v in frame)
        for u, v in combinations(frame, 2):
            assert dot(u, v) == 0
            assert all((x-y) % 2 == 0 for x, y in zip(u, v))
            assert leech([(x-y)//2 for x, y in zip(u, v)])
    counts = Counter(dot(x, y)//8 for x in X for y in Y)
    assert counts == {1: 462, -3: 111, 5: 3}
    print('Leech: two frames of 24. All cross pairings are odd:', dict(counts))


def plus_product(power, degree):
    # Coefficients of product (1+x^m)^power for positive or negative integer power.
    result = [1]+[0]*degree
    for m in range(1, degree+1):
        poly = [0]*(degree+1)
        for j in range(degree//m+1):
            coeff = comb(power, j) if power >= 0 else (-1)**j*comb(-power+j-1, j)
            for i in range(degree+1-m*j):
                poly[i+m*j] += coeff*result[i]
        result = poly
    return result


def spectra():
    # PPV (6.8): coefficients in q beginning at q^-1, with +24.
    temporal = plus_product(-24, 5)
    temporal[1] += 24
    assert temporal[:4] == [1, 0, 276, -2048]
    # PPV (6.9): coefficients in x=sqrt(q) beginning at x^0.
    spatial = [24]+[4096*v for v in plus_product(24, 5)]
    assert spatial[:3] == [24, 4096, 98304]
    assert 98580-98304 == 276 and 98580+98304 == 196884
    print('Time insertion, from q^-1:', temporal)
    print('Spatial twist, from q^0 in sqrt(q):', spatial)

    def excess(r):
        x = exp(-pi*r)
        p = 1
        for j in range(1, 21):
            p *= (1+x**j)**24
        # log of the neglected factor is bounded by the geometric tail.
        assert 24*x**21/(1-x) < 1e-50
        return 4096*x*p

    lo, hi = 2., 4.
    for _ in range(60):
        mid = (lo+hi)/2
        if excess(mid) > .5:
            lo = mid
        else:
            hi = mid
    print(f'Excess below half a state for beta*v/L above about {hi:.6f}.')
    for r in (2., 2.5, 3., 3.5):
        z = 24+excess(r)
        print(f'beta*v/L {r:3.1f}: twisted trace {z:12.8f}, '
              f'vacuum-normalized leading estimate {z*exp(-2*pi*r):.6g}')
    assert 24 < 24+excess(3.) < 24.5


if __name__ == '__main__':
    geometry()
    spectra()
