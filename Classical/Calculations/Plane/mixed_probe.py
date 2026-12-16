# SPDX-License-Identifier: Apache-2.0
"""Small finite checks for MixedProbe.md. Run with fromflag.py and test_sign.py."""
from collections import defaultdict
from itertools import product

import numpy as np
import fromflag as f
import test_sign as ts

if not __debug__:
    raise RuntimeError("Enable assertions")

I = sorted(f.infty)
turns = (2, 5, 6)


def echelon(A):
    """Nonzero rows of reduced row echelon form over F_3, with pivot columns."""
    A = np.array(A, dtype=np.int64) % 3
    pivots = []
    for col in range(A.shape[1]):
        i = len(pivots)
        rows = np.flatnonzero(A[i:, col])
        if not len(rows):
            continue
        j = i + rows[0]
        A[[i, j]] = A[[j, i]]
        A[i] = A[i] * A[i, col] % 3
        factors = A[:, col].copy()
        factors[i] = 0
        A = (A - factors[:, None] * A[i]) % 3
        pivots.append(col)
    return A[:len(pivots)], pivots


def intersection(A, B):
    """Eliminate the first block in the row span of (A,A) and (B,0)."""
    n = A.shape[1]
    rows, _ = echelon(np.block([[A, A], [B, np.zeros_like(B)]]))
    return rows[~rows[:, :n].any(axis=1), n:]


def geometry():
    # Reference identities on all four local stars, including signs.
    for i in sorted(f.D):
        a, b, c = sorted(f.D - {i})
        ts.verify([ts.P[a], ts.X, ts.P[b], ts.P[c]] * 3, ts.S[i])
    covered = {(d-j) % 13 for d in f.D for j in I}
    assert covered == set(range(13)) - set(I)
    assert all((-i) % 13 not in I for i in I)
    assert all(k not in I and (-k) % 13 not in I for k in turns)
    assert ts.product(ts.S[d] for d in f.D) == f.Z ^ f.omega
    assert ts.product(ts.S) == 0
    words = [sum(1 << ((d-j) % 13) for d in f.D) for j in range(13)]
    assert len(set(f.span(words))) == 2**12
    print("Reference stars verified. Binary rank of rotated lines 12.")


def tensor():
    R = f.lattice() % 3
    powers = [np.eye(24, dtype=np.int64)]
    for _ in range(13):
        powers.append(powers[-1] @ R % 3)
    assert np.array_equal(powers[13], powers[0])
    assert np.array_equal(R @ R.T % 3, powers[0])
    common = None
    constraints = []
    for j in I:
        missing = sorted((i+j) % 13 for i in I)
        assert set(missing) <= f.affine
        mask = f.points(missing)
        # Use every d whose three specified coefficient bits are equal.
        words = np.array([word for d, word in enumerate(f.code)
                          if (d & mask) in (0, mask)], dtype=np.int64)
        assert len(words) == 1024
        patterns = (words[:, None] >> np.arange(24)) & 1
        allowed = (patterns[:, :, None] == patterns[:, None, :]).all(axis=0)
        expected = np.eye(24, dtype=bool)
        ix = np.array(missing) - 1
        expected[np.ix_(ix, ix)] = True
        assert np.array_equal(allowed, expected)
        # R^j A R^(-j) supported at (a,b) gives A in the span of
        # R^(-j) e_ab R^j, an outer product of two rows of R^j.
        r = powers[j]
        basis = np.stack([np.outer(r[a], r[b]).ravel()
                          for a, b in zip(*np.nonzero(allowed))])
        assert len(basis) == 30
        constraints.append((r, allowed))
        common = basis if common is None else intersection(common, basis)
        print("Frame", j, "free triple", missing, "running dimension", len(common))
    assert common.shape == (5, 576)
    common = common.reshape(-1, 24, 24)
    passed = []
    for coeffs in product(range(3), repeat=5):
        A = np.einsum("i,ijk->jk", coeffs, common) % 3
        for r, allowed in constraints:
            assert not np.any((r @ A @ r.T % 3)[~allowed])
        for k in turns:
            B = powers[k].T @ A @ powers[k] % 3
            if np.any((A @ B - B @ A) % 3):
                break
        else:
            assert np.array_equal(A, A[0, 0] * powers[0])
            passed.append(int(A[0, 0]))
    assert sorted(passed) == [0, 1, 2]
    print("Of 243 linear candidates only the three scalars pass.")


def singletons():
    # P characters in the original short basis.
    chars = sum((ts.signs(ts.P[i]) < 0).astype(np.int64) << (i-1) for i in f.both)
    order = np.arange(len(f.short))
    seeds = np.zeros(len(order), dtype=bool)
    frames = []
    for j in range(13):
        if j in I:
            seeds[order[-ts.N:]] = True
            frames.append(order[552:-ts.N].reshape(759, 64))
        order = f.perm[order]
    assert len(frames) == 3 and seeds.sum() == 84480
    known = seeds.copy()
    H = ts.kernel_octad()
    assert np.array_equal(H @ H.T, 64 * np.eye(64, dtype=int))
    for frame in frames:
        for block in frame:
            seen = seeds[block]  # one simultaneous pass
            if not seen.any() or seen.all():
                continue
            classes = defaultdict(list)
            for col in np.flatnonzero(~seen):
                classes[chars[block[col]]].append(col)
            for cols in classes.values():
                rows, pivots = echelon(H[seen][:, cols])
                for row, pivot in zip(rows, pivots):
                    if np.count_nonzero(row) == 1:
                        known[block[cols[pivot]]] = True
    before = [int((~A).sum()) for A in (seeds, known)]
    on_W = [int((~A[-ts.N:]).sum()) for A in (seeds, known)]
    assert before == [13800, 1704] and on_W == [6144, 0]
    print("Unresolved short symbols", *before, "and original singletons", *on_W)


if __name__ == "__main__":
    geometry()
    tensor()
    singletons()
