# SPDX-License-Identifier: Apache-2.0
"""Exact finite checks for FirstCoordinateSearch.md. Python 3.8+, standard library.

No VOA is constructed. The mode, modular and representation-theoretic
identities that supply inputs to these calculations require separate proofs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def lin(*terms):
    """Linear combination of coefficient vectors."""
    return tuple(sum(t * v[i] for t, v in terms) for i in range(len(terms[0][1])))


def gram():
    # Coordinates N, A, B, N^2. Independent entries from the mode calculation.
    xx, yy, xy = (4, 3, 0, 0), (2, 3, 0, 0), (0, 3, -2, 0)
    dd = lin((1, xx), (4, yy), (-4, xy))
    assert dd == (12, 3, 8, 0)
    coeff = [F(1)]
    for j in range(1, 4):
        coeff.append(-coeff[-1] / (j * (9 - j)))
    assert coeff == [1, -F(1, 8), F(1, 112), -F(1, 2016)]
    pd = lin((1, dd), (36*coeff[1], (0, 2, 2, 0)),
             (24**2*coeff[2], (0, 1, 0, 0)),
             (48**2*coeff[3], (0, 0, 1, 0)))
    assert pd == (12, -F(6, 7), -F(15, 7), 0)
    assert lin((F(1, 3), pd), (F(2, 7), (0, 1, -1, 0)),
               (1, (0, 0, 1, -1))) == (4, 0, 0, -1)
    assert [2*p + 4*(F(1, 4)+p) - 16 for p in (0, 1)] == [-15, -9]
    print("Weight-five residual is N(4-N). Normal Hessian on W gives -15 and -9.")


def isolated():
    # Shifted energies in units of 1/36. Larger absolute momenta cost
    # more and integrality is excluded modulo three.
    for sign in (-1, 1):
        assert all((3*m+sign)**2 % 3 == 1 for m in range(-12, 13))
        costs = [(m, (3*m+sign)**2 - 1) for m in range(-12, 13) if m]
        assert min(v for m, v in costs if m % 2) == 3
        assert min(v for m, v in costs if not m % 2) == 24
        assert F(24 + min(3*8, 24, 36), 36) > 1
    assert F(24, 36) == F(2, 3)
    assert 5*F(9, 2) - 3**2 == F(27, 2)
    # Constant and sum of fourth powers in ||c||^2-||d||^2/4-2/3.
    assert lin((1, (F(2, 3), F(4, 3))), (-F(1, 4), (0, F(16, 3))),
               (-1, (F(2, 3), 0))) == (0, 0)
    print("Shifted bottom 2/3, next weight at least 4/3. Isolated quartic vanishes.")


def koszul():
    d, A = 196883, F(13858, 3)
    for flip, roots in [(1, (-F(7, 3), F(155, 3))),
                        (-1, (-F(1, 3), F(845, 3)))]:
        for x in roots:
            assert x*x == (F(496, 3)-116*flip)*x + F(965, 9)+F(40, 3)*flip
    assert (F(1, 3)+5)*(A+F(1, 3)+5)-F(d, 9) == F(25101, 9)
    assert (F(2, 3)+5)*(899+F(1, 3)+5)-2*A/3 == F(18405, 9)
    for r in range(17):
        bound = 2*4620 - 2*287*r - 2*277
        assert bound == 8686-574*r
        assert (bound > 0) == (r <= 15)
    assert 15**4 > F(644, 3)*15**2+F(2050, 9)
    assert (A-38-40)/3 >= 1500 and (d+2-A/10)/3 >= 65000
    assert 6*(15**2+1) == 1356 < 1500
    print("Koszul lower bound per wedge factor at r=15,16 is 76,-498.")


def extend(message):
    # Same cyclic Golay generator as ../Notes/check_triality.py.
    gen = sum(1 << j for j in (11, 9, 7, 6, 5, 1, 0))
    word = 0
    for j in range(12):
        if message & (1 << j):
            word ^= gen << j
    return word | (bin(word).count("1") % 2 << 23)


def weight(word):
    return bin(word).count("1")


def frames():
    # Sakuma values for two distinct axes, in units 1/1024.
    allowed = [0, 4, 5, 6, 8, 13, 32]
    for n, expected in [(26, [(13, 13)]), (32, [(0, 32), (32, 0)])]:
        assert [(a, b) for a, b in product(allowed, repeat=2) if a+b == n] == expected
    assert F(81+23, 8*32**2) == F(13, 1024)
    assert F(8, 8*8**2) == F(16, 1024)
    assert 852+759*64+3*24*2048 == 196884
    assert 4096**2 == 2**24 and 24-13+1 == 12
    for a, b in product((-3, -1, 1, 3), repeat=2):
        assert ((a-b)//2 - (a+b)//2) % 2 == 1
        assert ((a-b)//2 % 2 == 0) == (a % 4 == b % 4)
    words = {extend(i) for i in range(4096)}
    assert Counter(map(weight, words)) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    octads = sorted(w for w in words if weight(w) == 8)
    counts = Counter()
    for b, c in combinations(octads, 2):
        inter = b & c
        counts[weight(inter)] += 1
        if inter:
            assert inter not in words and (c ^ inter) not in words
    assert counts == {0: 11385, 2: 170016, 4: 106260}
    # The trilinear form contracts onto the full 11-dimensional dual.
    basis = [extend(1 << j) for j in range(12)]
    pivots = {}
    for x, y in combinations(basis, 2):
        row = sum((weight(x & y & z) % 2) << j for j, z in enumerate(basis))
        while row:
            pivot = row.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    assert len(pivots) == 11
    print("Rank of the triple-intersection contractions", len(pivots))
    # A shortest vector with numerator 2 on d detects the commutator.
    b, c = next((b, c) for b, c in combinations(octads, 2) if b & c)
    d = next(d for d in octads if weight(d & b & c) % 2)
    assert b & c & d == 1 << (3-1)
    assert (4*2*weight(b & c & d)//8) % 2 == 1
    print("Unordered octad pairs by intersection size", dict(sorted(counts.items())))
    print("Witness supports, one-based",
          [[i+1 for i in range(24) if w & (1 << i)] for w in (b, c, d)])


if __name__ == "__main__":
    gram()
    isolated()
    koszul()
    frames()
