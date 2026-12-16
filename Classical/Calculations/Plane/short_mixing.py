# SPDX-License-Identifier: Apache-2.0
"""Propagation in the three rotated octad bases of ShortMixing.md."""
from collections import defaultdict
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")


def character(q):
    """Twelve signs for the point pairs acting on the short symbol q."""
    return sum(1 << (k-1) for k in f.both
               if f.mul(q, f.point(k)) != f.mul(f.point(k), q))


def unit_rows(A):
    """Which standard basis vectors belong to the ternary row span?"""
    A = A.copy() % 3
    pivots = []
    for col in range(A.shape[1]):
        row = len(pivots)
        nonzero = np.flatnonzero(A[row:, col])
        if not len(nonzero):
            continue
        pivot = row + nonzero[0]
        A[[pivot, row]] = A[[row, pivot]]
        A[row] = A[row] * A[row, col] % 3
        factors = A[:, col].copy()
        factors[row] = 0
        A = (A - factors[:, None] * A[row]) % 3
        pivots.append(col)
    return [j for i, j in enumerate(pivots) if np.count_nonzero(A[i]) == 1]


def run():
    C = np.array([character(q) for q, *_ in f.short])
    E = [k | ((k.bit_count() & 1) << 6) for k in range(64)]
    H = np.array([[1 - 2 * ((a & b).bit_count() & 1) for a in E] for b in E])
    assert np.array_equal(H @ H.T, 64 * np.eye(64, dtype=int))
    order = np.arange(len(f.short))
    known = np.zeros(len(order), dtype=bool)
    frames = []
    for j in range(13):
        if j in f.infty:
            known[order[:552]] = known[order[-49152:]] = True
            frames.append(order[552:-49152].reshape(759, 64))
        order = f.perm[order]
    assert len(frames) == 3
    counts = [int((~known).sum())]
    while True:
        new = known.copy()
        for frame in frames:
            for octad in frame:
                seen = known[octad]
                if seen.all():
                    continue
                groups = defaultdict(list)
                for pos in np.flatnonzero(~seen):
                    groups[C[octad[pos]]].append(pos)
                for columns in groups.values():
                    for i in unit_rows(H[seen][:, columns]):
                        new[octad[columns[i]]] = True
        if np.array_equal(new, known):
            break
        known = new
        counts.append(int((~known).sum()))
    assert counts == [13326, 1104, 6, 0]
    print("Unresolved short symbols", *counts)


if __name__ == "__main__":
    run()
