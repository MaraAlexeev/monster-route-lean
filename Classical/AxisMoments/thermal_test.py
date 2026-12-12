# SPDX-License-Identifier: Apache-2.0
"""Exact certificates for ThermalTest.md. Run with python3 -B."""
from fractions import Fraction as Q
from math import comb, prod
from mixed_maximum import R, energies, mul, repaired

A = Q(1, 12)
S = Q(169, 12)
PRIMARY = [860672, 13471226, 4564, 1371991, 3498815, 1671, 1761,
           1527241, 74241, 99391, 33317, 96915, 31581, 4469, 29323,
           2707, 0, 1051, 203] + [0]*8 + [5]
P = [(Q(i, 9), m) for i, m in enumerate(PRIMARY)]


def multiplier(k):
    """First four coefficients of q^2 E4^i E6^j / Delta^2, 4i+6j=k."""
    z = [Q(1)]
    for n in range(1, 4):
        z = mul(z, [comb(47+j//n, 47) if j % n == 0 else 0
                    for j in range(4)])[:4]
    if k % 4:
        z = mul(z, [1, -504, -16632, -122976])[:4]
        k -= 6
    assert k >= 0 and k % 4 == 0
    for _ in range(k//4):
        z = mul(z, [1, 240, 2160, 6720])[:4]
    return z


def residues():
    assert len(P) == 28 and min(PRIMARY) >= 0 and sum(PRIMARY) == 21111144
    transverse = list(zip(energies, repaired))
    grade2 = transverse + [(Q(0), 1), (Q(2), 1)]
    descendants = transverse + [(h+1, m) for h, m in transverse if h]
    descendants += [(Q(0), 1), (Q(3), 1)]
    grade3 = descendants + P
    assert sum(m for _, m in grade3) == 21493760
    assert sum(m*(h-3*A) for h, m in grade3) == 0
    for t in [*range(2, 12), 13]:
        z = multiplier(26-2*t)
        trace = sum(m*R(t, A, h, 3) for h, m in grade3)
        trace += z[1]*sum(m*R(t, A, h, 2) for h, m in grade2)
        assert trace + z[3]*R(t, A, 0, 0) == 0
    print("Grade 3 residues and primary count passed")


def ratio(roots, top):
    """The missing 12th moment drops out when the 13 roots sum to S."""
    roots = roots + [S-sum(roots)]

    def value(x):
        return prod(x-r for r in roots)

    return sum(m*value(h) for h, m in P)/value(top)


def bounds():
    r = [Q(k, 1000) for k in (107, 359, 664, 1048, 1565)]
    for count, b in enumerate([Q(2789, 1000), Q(11, 4), Q(8, 3),
                               Q(5, 2), Q(2)], 1):
        roots = [Q(0), b]+2*r
        d = S-sum(roots)
        assert max(r) < b < 3 < d and b+d > 6
        lower = ratio(roots, Q(3))
        assert count-1 < lower < count
        print("Above", b, "at least", count)
    r = 2*[Q(k, 1000) for k in (20, 119, 436, 819, 1325, 1737)]
    b = Q(299, 100)
    d = S-sum(r)
    assert max(r) < b < 3 < d and max(r)+d > 6
    assert 5 < ratio(r, b) < 6
    print("At or above", b, "at most 5")
    r = [Q(i, 9) for i in (0, 1, 3, 4, 7, 8, 9, 10, 13, 16, 17, 26)]
    d = S-sum(r)
    assert d == Q(17, 12)
    assert all((h-d)*prod(h-x for x in r) <= 0 for h, _ in P if h < 3)
    assert 4 < ratio(r, Q(3)) < 5
    print("On the ninths grid exactly 5 at 3")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    residues()
    bounds()
