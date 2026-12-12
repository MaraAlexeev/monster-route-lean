# SPDX-License-Identifier: Apache-2.0
"""Finite parts of MixedRigidity.md. Python 3.9 or newer, no external packages."""
from itertools import combinations
from fractions import Fraction as Q
from check_triality import extend, ALL


def rank(words):
    pivots = {}
    for word in words:
        while word:
            i = word.bit_length()
            if i not in pivots:
                pivots[i] = word
                break
            word ^= pivots[i]
    return len(pivots)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    code = {extend(j) for j in range(4096)}
    octads = [w for w in code if bin(w).count("1") == 8]
    assert len(octads) == 759 and rank(octads) == 12
    for k in range(24):
        others = [i for i in range(24) if i != k]
        # The 22 star edges span all pairs of positions away from k.
        i = others[0]
        columns = []
        for word in octads:
            support = [j for j in others if (word >> j) & 1]
            # Signs on an octad lift with the k-th coordinate of x negative.
            signs = {j: (-1 if t < (2 if len(support) == 7 else 4) else 1)
                     for t, j in enumerate(support)}
            if len(support) == 7:
                signs[k] = 1
            assert len(signs) == 8 and sum(signs.values()) % 4 == 0
            assert sum(signs.values()) - 4*signs.get(k, 0) == 0
            # Modulo two, signed half-roots paired with alpha_i-alpha_j.
            columns.append(sum(((signs.get(i, 0) - signs.get(j, 0)) % 2) << t
                               for t, j in enumerate(others[1:])))
        assert rank(columns) == 11
        # The neighbors obtained by flipping an octad avoiding k span
        # all 2048 words after quotienting by global complement.
        assert ALL in code
        assert rank([w for w in octads if not (w >> k) & 1]) == 11
    print("All 24 positions passed. Binary pairing rank 11, combined rank at least 22.")

    # Three lines in a plane, x=(2,0), y=(1,sqrt(3)), z=y-x.
    # Coordinates are in the orthogonal basis (1,0),(0,sqrt(3)).
    def matrix(v):
        return [[int(i == j) - 2*v[i]*v[j]*(1, 3)[j] for j in range(2)]
                for i in range(2)]
    A, B, C = map(matrix, [(2, 0), (1, 1), (-1, 1)])
    trace = 22 + sum(A[i][j]*B[j][k]*C[k][i]
                     for i in range(2) for j in range(2) for k in range(2))
    assert trace == 112
    # Test parallel, perpendicular, and their sum. Only two sign choices survive.
    cases = [(q, r) for q in (-1, 1) for r in (-7, 7)
             if all((q*(1-t) + r*t)**2 == (1-8*t)**2 for t in (0, 1, Q(1, 2)))]
    assert cases == [(-1, 7), (1, -7)]
    print("Relative signs fixed. Oscillator trace on a neighbor triangle:", trace)


if __name__ == "__main__":
    main()
