# SPDX-License-Identifier: Apache-2.0
"""Verify the small linear algebra certificate of PairGram.md, over F_3.

Run beside fromflag.py. Only NumPy and the standard library are used.
The line commutation for the reference solution is a separate input.
"""
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def echelon(rows):
    """Ordinary mod-three row elimination with a bitset for each nonzero value."""
    def bits(value):
        for row in np.packbits(rows == value, axis=1, bitorder='little'):
            yield int.from_bytes(row.tobytes(), 'little')

    pivots = {}
    for a, b in zip(bits(1), bits(2)):
        while a | b:
            j = (a | b).bit_length()-1
            if b >> j:
                a, b = b, a
            if j not in pivots:
                pivots[j] = a, b
                break
            c, d = pivots[j]
            # Subtract (c,d) from (a,b), recording the 1 and -1 positions.
            z, t = ~(a | b), ~(c | d)
            a, b = (a & t) | (d & z) | (b & c), (b & t) | (c & z) | (a & d)
    return pivots


def unpack(a, b, size=276):
    return [(a >> i & 1) + 2*(b >> i & 1) for i in range(size)]


def kernel_line(A):
    """A left null vector, with a check that its line is the entire kernel."""
    P = echelon(A.T)
    assert A.shape == (276, 276) and len(P) == 275
    a = 1 << (set(range(276))-set(P)).pop()
    b = 0
    for j in sorted(P):
        c, d = P[j]
        x = ((a & d).bit_count() + (b & c).bit_count()
             - (a & c).bit_count() - (b & d).bit_count()) % 3
        if x == 1:
            a |= 1 << j
        if x == 2:
            b |= 1 << j
    u = np.array([unpack(a, b)], dtype=np.int16)
    assert u.any() and not (u @ A % 3).any()
    return u


def check():
    # For each nontrivial rotation every pair has a representative outside
    # the rotated pairs. Also check in the inverse direction, by all j.
    dest = np.arange(552)
    for _ in range(12):
        dest = f.perm[dest]
        assert np.all((dest[:276] >= 552) | (dest[276:] >= 552))

    # R represents 4R mod 3 = R mod 3. T[k] is the off-diagonal compression.
    R = f.lattice() % 3
    A = np.eye(24, dtype=np.int16)
    i, j = np.array(f.pairs).T
    T, C = [], []
    for _ in range(13):
        T.append((A[i[:, None], i]*A[j[:, None], j]
                  + A[i[:, None], j]*A[j[:, None], i]) % 3)
        C.append(A[:, i]*A[:, j] % 3)
        A = A @ R % 3
    T = np.array(T, dtype=np.int16)
    assert np.array_equal(A, np.eye(24))
    assert np.array_equal(T[1:].transpose(0, 2, 1), T[:0:-1])
    # The diagonal components of F U^(-1), F U^(-2) are twice these rows.
    assert len(echelon(np.vstack([C[1].T, C[2].T]))) == 23

    # Each dot product sums <= 276 nonnegative terms of size <= 4.
    W = kernel_line((T[1]+T[5]) % 3)
    ranks = [1]
    for _ in range(6):
        rows = np.vstack([W, W @ T[1] % 3, W @ T[2] % 3, W @ T[3] % 3])
        W = np.array([unpack(a, b) for a, b in echelon(rows).values()],
                     dtype=np.int16)
        ranks.append(len(W))
    assert ranks == [1, 4, 13, 40, 98, 146, 174]
    # The single diagonal unit at position 2 suffices to detect the radical.
    h = np.sum(C, axis=0)[1] % 3
    assert len(echelon(np.vstack([W, h]))) == 174 and h.any()
    print('Gram comparison, trace-zero span, kernel and radical test passed.')
    print('Successive dimensions', ranks)


if __name__ == '__main__':
    check()
