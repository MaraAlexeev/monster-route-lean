# SPDX-License-Identifier: Apache-2.0
"""Scalar checks for Count.md, RealDegree.md and Certificates.md. No external data required."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial, prod

from pair_test import d, pairs, test as selector


def check_bound():
    # Each neighbor of a has scaled inner product 32 with a and its partner.
    # Remove the a component from the sum of the two neighbors.
    norm = 2*256 + 2*32 - Q(64**2, 256)
    difference = 2*(256-32)
    assert norm == 560 and difference == 448
    for diag, cross, connected in [(13, 5, 1), (5, 13, 1), (4, 4, 0)]:
        assert 2*(diag+cross) - Q(64**2, 256) == 20*connected
        assert Q(2*(diag-cross), difference)**2 == Q(connected, 784)
    assert 1 - Q(norm, 20*784) == Q(27, 28)
    k = 4371*4372
    assert k == 19110012
    for p, r in pairs:
        if p*r:
            assert selector(p, r) == -945*(2025*(p == 256) + (p == 32))
    rank = comb(d+2, 3)
    cap = rank*(2025**2+k)//2025**2
    assert rank == 1271979236456370 and cap == 7199743533955426
    orbit = 97239461142009186000
    formal = orbit - 49609712911192813665
    assert formal - cap == 47622548487282416909
    assert orbit > 13500*cap and formal > 6600*cap
    assert Q(5, 7) < Q(35, 36)**2 < 1
    assert Q(9, 35)*2*Q(35, 36)*2 == 1  # derivative coefficient
    print("Maximum count without perpendicular axes", cap)
    print("Minimum formal rank loss in that case", formal-cap)


def check_degree():
    # The boundary cap and the two component inequalities in RealDegree.md.
    assert Q(34, 9)**2 > Q(80, 7)
    assert (125*Q(34, 9)-32)**2 > 96**2*21
    assert min(h*(17-36*h) for h in [Q(1, 5), Q(2, 5)]) == Q(26, 25)
    assert Q(49, 5)**2 > 37
    # Chebyshev denominator, binomial tail and total tensor degree.
    assert Q(36, 35) + Q(35, 36) == 2*Q(2521, 2520)
    assert Q(36, 35)**90 > 12
    assert Q(7, 6)*Q(27, 4)/36 == Q(7, 32)
    assert Q(4, 3)*Q(7, 8)**10 < Q(1, 2)
    m = (d+1)//2
    assert m >= 10 and 2*m == d+1
    assert d+1 + 2*(89*m + (2*m-1)*90) == 53158500
    print("Sharp boundary and degree approximation constants passed")


def check_spectrum():
    n, b = Q(11, 12), Q(5, 3)
    trace = [196883, 0, Q(13858, 3)*n, 899*b*n,
             Q(644, 3)*b*b*n + Q(2050, 9)*n*n,
             Q(175, 3)*b**3*n + Q(1075, 9)*b*n*n]
    mult = [12762, 141701, 14441, 965, 19637, 4175, 1067, 1067, 1067]
    for k, expected in enumerate([196882, 32812, 9700, 4396, 2500, 1612]):
        shifted = sum(comb(k, j)*trace[j]*Q(1, 6)**(k-j) for j in range(k+1))
        assert shifted - Q(11, 6)**k == expected
        assert sum(a*Q(j, 9)**k for j, a in enumerate(mult)) == expected
    print("Charge-two spectral control passed through power five")


def W(a, b, c):
    s, p = a+b+c, a*b+b*c+c*a
    return (17*s-212)*(s*s-4*p) + 168*a*b*c


def check_cubic():
    triples = combinations_with_replacement([0, 1, 8], 3)
    assert [t for t in triples if W(*t) == 0] == [
        (0, 0, 0), (0, 1, 1), (0, 8, 8), (1, 1, 8)]
    # Check identities polynomial in t at more points than their degrees.
    for t in range(-3, 5):
        assert W(0, t, t) == 0
        assert W(32, t, t) == 32*(10624 - 240*t + 32*t*t)
        assert W(32, t, t)*t - 16*96*t*(216+t) == 16*64*t*(t-1)*(t-8)
    assert 384*2*248*32 == 64*95232
    assert 95232 == 4*32*31*24
    for t in [0, 1, 8, 32]:
        assert W(32, t, t)*t == 16*96*t*(216+t)*(3 if t == 32 else 1)
    print("All low fusion triples and axis-line identities passed")


def check_control():
    for m in range(1, 41):
        terms = [j-Q(1, 2) for j in range(m+1)]
        top = sum((-1)**(m-j)*comb(m, j)/t for j, t in enumerate(terms))
        assert top == (-1)**m*factorial(m)/prod(terms) != 0
    print("Boolean reciprocal coefficients passed through 40 variables")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_bound()
    check_degree()
    check_spectrum()
    check_cubic()
    check_control()
