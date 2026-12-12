#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact checks for ThirdTrace.md. Python 3.8+, standard library only.

Use the words themselves for the moments and all 4,096 Fourier blocks.
No vertex-operator identities or spin matrices are tested here.
"""
from fractions import Fraction as Q
from itertools import combinations

from check_triality import ALL, N, extend

POSITIONS = range(N)
WORDS = [extend(m) for m in range(4096)]
OCTADS = [(m, w) for m, w in enumerate(WORDS) if bin(w).count("1") == 8]
DEGREE = 14168


def vector(k, word):
    """Unit vector scaled by sqrt(32)."""
    return [(-3 if k == i else 1) * (-1 if word >> i & 1 else 1)
            for i in POSITIONS]


def edge_weight(k, l, octad):
    if k == l:
        return 0 if octad >> k & 1 else 7
    return 6 if (octad >> k & 1) and (octad >> l & 1) else 0


def check_moments():
    # A common sign change removes the word at the first endpoint.
    for k in POSITIONS:
        x = vector(k, 0)
        assert sum(t*t for t in x) == 32
        degree = 0
        first = [0] * N
        second = [[0] * N for _ in POSITIONS]
        for l in POSITIONS:
            for _, octad in OCTADS:
                weight = edge_weight(k, l, octad)
                if not weight:
                    continue
                y = vector(l, octad)
                assert sum(a*b for a, b in zip(x, y)) == 16
                degree += weight
                for i, a in enumerate(y):
                    first[i] += weight*a
                    row = second[i]
                    for j in range(i + 1):
                        row[j] += weight*a*y[j]
        assert degree == DEGREE
        for i in POSITIONS:
            assert 2*first[i] == degree*x[i]
            for j in range(i + 1):
                assert 92*second[i][j] == degree*(96*(i == j) + 20*x[i]*x[j])
    print("Neighbor moments and degree", DEGREE, "pass at all 24 positions.")


def characters():
    """Smallest coordinate sets for every character of the message group."""
    generators = [WORDS[1 << j] for j in range(12)]
    single = [sum(((g >> i) & 1) << j for j, g in enumerate(generators))
              for i in POSITIONS]
    assert len({0, *single}) == N + 1  # Pairwise independent signs.
    supports = {}
    for size in range(5):
        for subset in combinations(POSITIONS, size):
            mask = 0
            for i in subset:
                mask ^= single[i]
            supports.setdefault(mask, set(subset))
    assert len(supports) == 4096
    reversal = WORDS.index(ALL)
    for mask, support in supports.items():
        assert bin(mask & reversal).count("1") % 2 == len(support) % 2
    return [supports[m] for m in range(4096)]


def fourier_entries(k, l):
    """Unnormalized Walsh transform of adjacency between positions k and l."""
    entries = [0] * 4096
    for m, octad in OCTADS:
        entries[m] = edge_weight(k, l, octad)
    step = 1
    while step < len(entries):
        for start in range(0, len(entries), 2*step):
            for j in range(start, start + step):
                a, b = entries[j], entries[j + step]
                entries[j], entries[j + step] = a+b, a-b
        step *= 2
    return entries


def check_spectrum():
    supports = characters()
    size = [len(t) for t in supports]
    # All row sums in the weighted maximum norm, before dividing by row weight.
    weights = [[max(1, 4-len(t)) if i in t else 1 for i in POSITIONS]
               for t in supports]
    sums = [[0] * N for _ in supports]
    positive = [[0] * N for _ in supports]
    # Diagonal index 0 outside T, 1 inside. Off-diagonal index = number inside.
    diagonal = [(3542, None), (1078, 3542), (182, 1078), (-42, 182), (-42, -42)]
    off = [(462, None, None), (210, -462, None), (78, -210, 462),
           (18, -78, 210), (None, -18, 78)]
    for k in POSITIONS:
        for l in range(k, N):
            for m, value in enumerate(fourier_entries(k, l)):
                s, t = size[m], supports[m]
                if k == l:
                    assert value == diagonal[s][k in t]
                else:
                    inside = (k in t) + (l in t)
                    if s == 4 and inside == 0:
                        assert value in (-18, 78)
                    else:
                        assert value == off[s][inside]
                    if s == 4 and value == 78:
                        positive[m][k] += 1
                        positive[m][l] += 1
                    sums[m][l] += abs(value)*weights[m][k]
                sums[m][k] += abs(value)*weights[m][l]
    assert set(sums[0]) == {DEGREE} and 3542 - 462 == 3080
    maxima = [3080, 0, 0, 0, 0]
    for m in range(1, 4096):
        s = size[m]
        if s == 4:
            assert set(positive[m]) == {3}
        maxima[s] = max(maxima[s], max(Q(a, b) for a, b in zip(sums[m], weights[m])))
    assert maxima == [3080, 7084, 3850, 2240, 636]
    print("All 4096 Fourier blocks pass. Bounds by size:", *map(int, maxima))


def check_inequality():
    # E[H_z H_y] = I - 16 E[P_y] + 32 (E[P_y] - P_x/2).
    parallel = 1 + 16*Q(1, 4) - 16
    perpendicular = 1 + 16*Q(3, 92)
    assert parallel == -11 and perpendicular == Q(35, 23)
    a = parallel / (-7) - Q(5, 2)*Q(7084, DEGREE)
    b = perpendicular - Q(3850, DEGREE) - 8*Q(3, 92)
    determinant = a*b - 9*Q(3, 92)
    assert a > 0 and determinant > 0
    assert 24-24+64*Q(3, 4)+512*Q(1, 8) == 112
    assert 49*Q(11, 7) + 23*Q(35, 23) == 112
    print("Strict residual bound passes. Determinant =", determinant)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    assert len(set(WORDS)) == 4096 and len(OCTADS) == 759
    check_moments()
    check_spectrum()
    check_inequality()
