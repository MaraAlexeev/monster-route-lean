#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the finite parts of FollowTheTurn.md. Python 3.8+, no dependencies.

This uses one explicit binary code. It does not construct a vertex algebra,
verify intertwining operators, or assume the Monster multiplication table.
"""
from collections import Counter
from itertools import combinations
from fractions import Fraction as Q

N = 24
ALL = (1 << N) - 1
# A degree-11 binary generator of the cyclic Golay code of length 23.
GENERATOR = sum(1 << j for j in (11, 9, 7, 6, 5, 1, 0))


def extend(message):
    word = 0
    for j in range(12):
        if (message >> j) & 1:
            word ^= GENERATOR << j
    return word | ((bin(word).count("1") % 2) << 23)


def test_coordinates(reps, k):
    """Select an independent set of probes away from the oscillator k."""
    off = [j for j in range(N) if j != k]
    signatures = [0] * len(reps)
    probes = []
    for b in off[1:]:
        a = off[0]
        trial = [(v << 1) | (((w >> a) ^ (w >> b)) & 1)
                 for v, w in zip(signatures, reps)]
        if len(set(trial)) > 2 ** len(probes):
            probes.append((a, b))
            signatures = trial
    assert len(probes) == 11 and set(signatures) == set(range(2048))
    # Each binary signature singles out one ordinary line on this slice.
    return probes


def main():
    words = {extend(i) for i in range(4096)}
    weights = Counter(bin(w).count("1") for w in words)
    assert weights == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    generators = [extend(1 << j) for j in range(12)]
    assert all(bin((x & y)).count("1") % 2 == 0 for x in generators for y in generators)
    octads = [w for w in words if bin(w).count("1") == 8]
    assert all(len({word & octad for word in words}) == 128 for octad in octads)
    # Pair characters are distinct, nonconstant, and attain all four sign pairs.
    probes = [(1 << a) | (1 << b) for a, b in combinations(range(N), 2)]
    assert len({tuple(bin((w & v)).count("1") % 2 for w in generators)
                for v in probes + [0]}) == 277
    assert all(len({word & v for word in words}) == 4 for v in probes)
    for k in range(N):
        reps = sorted(w for w in words if not (w & (1 << k)))
        assert len(reps) == 2048
        assert {w ^ ALL for w in reps} == words - set(reps)
        tests = test_coordinates(reps, k)
        if k == 0:
            print("Example with k=0, zero-based indices:", tests)
        flips = [w for w in reps if bin(w).count("1") == 8]
        assert len(flips) == 506
        # Two flips at the starting position, then at most one change of position.
        assert {0, *flips} | {x ^ y for x, y in combinations(flips, 2)} == set(reps)
    ordinary = N * len(words) // 2
    momenta_in_L = (4 * len(probes) + 128 * len(octads)) // 2
    fixed = N * (N + 1) // 2 + momenta_in_L
    assert (fixed, ordinary, fixed + 3 * ordinary) == (49428, 49152, 196884)
    # Ising weights at the first excited level and residues in arbitrary degree.
    residues = (Q(0), Q(1, 16), Q(1, 2))
    products = set()
    for a in residues:
        for b in residues:
            value = 2 * (a - b)
            if (a + b) % Q(1, 2) == Q(1, 16):
                assert value.denominator == 8
                products.add(value)
            elif (a + b) % 1 in {Q(t*t, 8) % 1 for t in range(8)}:
                assert value.denominator == 1
    assert products == {Q(i, 8) for i in (-7, -1, 1, 7)}
    print("All 24 slices pass. Code weights:", dict(sorted(weights.items())))
    print(f"Dimensions: {fixed} + 3 * {ordinary} = {fixed + 3 * ordinary}")
    print("Twisted multiplication eigenvalues:", *sorted(products))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    main()
