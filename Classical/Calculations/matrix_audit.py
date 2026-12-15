# SPDX-License-Identifier: Apache-2.0
"""Exact bounds for MatrixAudit.md. No numerical linear algebra required."""
from fractions import Fraction as F
from math import factorial, prod


def main():
    eps = F(2475, 10000)
    delta = F(352, 1000)
    assert F(98334, 1000) - F(2256, 23) < eps < 2 * delta**2
    assert eps < F(1, 4)
    m = F(556, 100)
    assert (m/4 - F(24, 23))**2 > F(23, 48) * eps
    lo, hi = 2-delta, 2+delta
    b = F(48,256) + F(2,16) + hi/2
    twist = 12 + 2*lo - 2*b - F(1,4) - 2*hi - m
    assert twist > F(9,5)
    print("twisted margin >", twist)

    z = F(6, 7)
    cutoff = F(73, 100)
    d1 = F(23,48) + z/12 + F(11,6)*F(23,24)*z**2 - z
    assert d1 == F(2315,2352)
    momentum = 8 * (2 - F(12,23) - cutoff - (1 + eps + d1/4)/2)
    assert momentum > F(1,100)
    print("momentum margin >", momentum)

    mu = F(5,26)
    g0 = F(54,1000)
    assert (F(1,2) + delta/7)**2 < F(1,4) + g0
    assert 48 - mu**2*F(24*26,3) - F(48,23*3) < 40
    assert hi < F(1534,1000)**2
    assert (F(1534,1000)+delta/14)**2 < F(5,2)
    # 1/sqrt(2) < 0.71 in the matrix operator estimate.
    c = F(2,3) * (F(1,23) + mu)
    err = F(2,3)*F(1,2)*F(71,100) + F(2,21)*delta
    assert max(1-c, c) + err < F(6,5)

    # Each ordered triple records the three opposite-edge multiplicities
    # of a loopless 4-regular graph on four labelled vertices.
    weights = {}
    for i in range(5):
        for j in range(5-i):
            triple = (i, j, 4-i-j)
            key = tuple(sorted(triple, reverse=True))
            factor = factorial(4) // prod(factorial(k) for k in triple)
            weights[key] = weights.get(key, 0) + factor**2
    assert weights == {(4,0,0): 3, (3,1,0): 96, (2,2,0): 108, (2,1,1): 432}
    fourth = 24**2 * (3*40**2 + 96*F(5,2)*40 +
                       (108+432)*F(6,5)**2*40) / prod(range(24,39,2))
    assert fourth == F(79,2351440)
    print("fourth central moment <", fourth)

    step = (cutoff-mu)/200
    y = F(0)
    for j in range(200):
        s = mu + j*step
        y += step * ((s-mu)**4 + 13*(s-mu)*y)/(s*(1-s) + g0 + step)
    assert y > F(5467,10000)
    union = 98280*fourth/(13*(cutoff-mu)*y)
    assert union < F(865,1000)
    print("test endpoint", float(y), "union bound", float(union))


if __name__ == "__main__":
    main()
