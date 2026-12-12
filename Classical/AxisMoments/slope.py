# SPDX-License-Identifier: Apache-2.0
"""Exact checks for Slope.md and LeechBoundary.md. Python 3 standard library."""
from fractions import Fraction as Q
from mixed_maximum import dot, moments, mul


def derivative():
    threshold, C = Q("2.81"), Q("7.947")
    assert 8 * threshold**2 > C**2
    D, radius = Q("0.0535"), Q("0.15")
    assert all(d - d**2 / (4*C) > 8-C for d in (D, 16))
    assert 3 - 3*radius**2/4 - 4*radius >= Q("2.38")
    assert Q("2.38") * radius**2 > D
    assert (4 - D)**2 > Q(80, 7)

    # Squaring 2T^2 + 9Z^2/16 >= T sqrt(T^2 + 4Z^2).
    k = Q(9, 16)
    assert (4*k - 4)**2 < 4*3*k**2
    loss = 3*radius**2 / 2
    assert 2-k-loss >= Q("1.4") and (1-loss)**2 > 32*radius**2
    table = [(32, 256), (13, 13), (4, 4), (8, 0), (4, 32), (6, 6), (5, 13)]
    bounds = {}
    for i, j in table:
        a, b = Q(i, 256), Q(j, 256)
        gamma = 4*a/(1+a)
        w = 4*a + 12*a*a - 7*(1-b)/128
        transverse = w - 32*a*a/(1+a)
        assert transverse >= 0 and gamma < Q("1.4")
        bounds[i, j] = 4*a - 2*gamma*a - transverse/(Q("1.4")-gamma)
    assert min(bounds, key=bounds.get) == (4, 32)
    assert min(bounds.values()) == Q(154007, 2895360) > 8-C
    mu = Q("1.992")
    assert mu**2 + mu**4/4 > threshold**2
    print("Minimum loss for positive overlap:", min(bounds.values()))


def leech():
    a, b = [-Q(1, 12), 1], [-Q(1, 3), 1]
    coeff = mul([0, 1], [Q(3, 4), -1], a, a, b, b, [Q(53, 24), -1])
    assert coeff[6:] == [-Q(91, 24), 1]
    M = moments(Q(1))
    pairs = 98280
    assert M[0] == 23 + 275 + 24*4096 + pairs

    def other(f):
        return 23*f(Q(1)) + 23*4096*f(Q(1, 16)) + 4096*f(Q(9, 16))

    def poly(x):
        return dot(coeff, [x**i for i in range(8)])

    assert dot(coeff, M) == other(poly) == Q(194557, 31104)
    assert all(poly(Q(i*i, 12)) == 0 for i in range(4))
    sums = []
    total = Q(2*pairs)
    for j in (1, 2, 3):
        total *= Q(24*(2*j-1), 24+2*(j-1))
        assert total == 2*12**j * (M[j]-other(lambda x: x**j))
        sums.append(total)
    assert sums == [196560, 544320, 2332800]
    assert sums[2] / sums[1] == Q(30, 7) > 4
    count = (sums[2] - 5*sums[1] + 4*sums[0]) / 360
    assert count == 1104 and count/4 == 23*24//2 == 276
    print("Shortest-shell sum:", dot(coeff, M) - other(poly))
    print("Oriented nearest directions:", count/2, "lines:", count/4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    derivative()
    leech()
