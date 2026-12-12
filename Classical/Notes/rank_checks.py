# SPDX-License-Identifier: Apache-2.0
"""Finite arithmetic in MissingHalf, InversionSigns, WeightThree and OneBitGap.
Python 3.8+, no dependencies. These tests do not certify the VOA arguments.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "AxisMoments"))
from commuting_coordinates import binary_rank
from square_zero import extend, weight


def odd_count(norm):
    moments = [F(1)]
    for j in range(4):
        moments.append(moments[-1]*F(4*norm*(2*j+1), 24+2*j))
    result = F(0)
    for s in (1, 9):
        p = [F(1)]
        for t in (0, 1, 4, 9, 16):
            if s != t:
                p = [(u-t*v)/(s-t) for u, v in zip([0]+p, p+[0])]
        result += sum(a*m for a, m in zip(p, moments))
    return 98280*result


def leech():
    assert 32*2**15 == 1048576 > comb(36, 5) == 376992
    assert 1 + 196560//2 + 16773120//2 + 398034000//48 == 2**24
    assert [odd_count(s) for s in (4, 8)] == [47104, 49152]
    assert [odd_count(s)/2048 for s in (4, 8)] == [23, 24]
    assert 300 + 98280 + 24*4096 == 196884
    a = [8] + [0]*23
    b = [-3, 5, -3] + [1]*21
    assert sum(t*t for t in b) == sum(t*t for t in a) == 64
    assert sum(x*y for x, y in zip(a, b)) == -3*8
    print("24: candidate multiplicities 23, 24. Dimension with 24 copies is 196884.")


def boundary():
    allowed = [0, 4, 5, 6, 8, 13, 32, 256]
    assert F(256, 32) == 8
    assert [(a, b) for a, b in product(allowed, repeat=2) if a+b == 8] == [
        (0, 8), (4, 4), (8, 0)]
    for a, b in product(allowed, repeat=2):
        u = a+b
        if u < 8:
            assert min(a, b) == 0
        local_mean = F(u, 16)+F(15, 16*31)*(256-u)
        assert local_mean == 8+F(u-8, 31)
    assert [F(t*(4-t), 3) for t in (0, 1, 4, 16)] == [0, 1, 0, -64]
    assert (F(1, 8)-F(1, 256))*8192 == 992 == 32*31
    print("32: nonconstant overlap profiles occupy exactly 992 lines.")


def double_code():
    roots = set()
    for i, j in combinations(range(48), 2):
        for a, b in product((-1, 1), repeat=2):
            v = [0]*48
            v[i], v[j] = a, b
            roots.add(tuple(v))
    neighbors = {r for r in roots if abs(r[0]+r[24]) == 1}
    assert len(neighbors) == 8*(48-2)
    # Adding suitable neighbors fills every pair of indices off the two
    # chosen positions. Check the remaining same-support roots separately
    # by enumeration of all pair sums which are roots.
    sums = set()
    for u, v in combinations(neighbors, 2):
        w = tuple(a+b for a, b in zip(u, v))
        if w in roots:
            sums.add(w)
    assert neighbors | sums == roots
    assert F(48, 8) == 6
    print("48: the", len(neighbors), "neighbors of a cross-block root generate",
          len(roots), "roots.")


def weight_three():
    # The three moments of (u,v)^2, for u^2 = 4 and v^2 = 6 in Leech.
    m1 = F(24, 24)
    m2 = m1 * F(24*3, 26)
    m3 = m2 * F(24*5, 28)
    assert m3/m2 == F(30, 7) > 4
    assert 196560*(m3-5*m2+4*m1)/(2*9*8*5) == 552
    words = {extend(i) for i in range(4096)}
    octads = [w for w in words if weight(w) == 8]
    dodecads = [w for w in words if weight(w) == 12]
    assert len(octads) == 759 and len(dodecads) == 2576
    assert binary_rank(octads) == 12
    assert len(octads)*comb(8, 5) == comb(24, 5)
    # Check every dodecad and every octad in one Golay block.
    for w in dodecads:
        intersections = [weight(w & o) for o in octads]
        assert max(intersections) == 6
        assert intersections.count(6)*comb(6, 5) == comb(12, 5)
    assert len(words)**2//2 == 2**23
    allowed = [v for v in product((-1, 1), repeat=3) if v[0]*v[1] == v[2]]
    assert sorted(v.count(-1) for v in allowed) == [0, 2, 2, 2]
    print("48: 552 oriented Leech choices. All 2576 dodecads pass."
          " Three nonidentity sign patterns on the three blocks.")


def gap():
    # Check boundary arithmetic only. The dimension estimates require proofs.
    for m in range(1, 11):
        assert F(comb(2*m, m), comb(2*m, m+1)) == 1+F(1, m)
    for n in (F(3), F(4), F(5)):
        p = n/(1+2*n)
        d = 1-2*p
        assert n*d == p
        if n == 3:
            assert p-d == 2*d and p == F(3, 7)
        else:
            assert p-d+p-(n-3)*d == 2*(1-p)-p
    print("Dimension thresholds: 3/7, 4/9, 5/11.")


if __name__ == "__main__":
    leech()
    boundary()
    double_code()
    weight_three()
    gap()
