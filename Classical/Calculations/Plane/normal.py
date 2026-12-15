# SPDX-License-Identifier: Apache-2.0
"""Small normal-generation certificate. Place beside frames.py and fromflag.py."""
import numpy as np
import fromflag as f
from frames import binary_sign

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def orbit12(v):
    out = []
    for _ in range(12):
        out.append(v)
        v = f.singer(v) % f.Z
    return out


def y(q):
    # SignLift.md for e = B_1. The low bit evaluates a functional at e.
    a, b = q & f.m, (q >> 12) & f.m
    p = (b & f.omega).bit_count() & 1
    s = (f.theta[a] & 1) ^ (p & b)
    return binary_sign(1, q % f.Z) ^ (q & f.Z) ^ (s * f.Z)


def verify():
    # T_Omega acts by -1 precisely on the W and N families, as does z^X.
    w = f.omega
    assert all((((q >> 12) & w).bit_count() & 1) == (shape == 'single')
               for q, shape, *_ in f.short)
    A = orbit12(w)
    B = orbit12(y(A[1]) % f.Z)
    assert rank(A) == rank(B) == 12 and rank(A + B) == 24
    print("Two lists of twelve frame images span all 24 bits.")

    # This checks signed conjugation on actual Pauli generators.
    for j in range(24):
        q = 1 << j
        for _ in range(12):
            q = y(f.singer(q))
        assert q == 1 << j
    print("(U Y)^12 fixes every signed Pauli generator.")

    # Resolve the remaining scalar by the actual matrices on one spin vector.
    U = f.act_u(f.lattice().astype(np.float32), f.spin())
    X = f.act_x()
    signs = np.array([1 - 2 * ((q >> 12) & 1) for q, *_ in f.short])
    assert f.representatives == list(range(2048))
    shift = np.arange(2048) ^ 1

    def T(v):
        A, L, M, N = v
        return A, f.trits(L * signs), M[shift], N[shift]

    v = f.startstate()
    v[0][:] = 0
    v[2][0, 0] = 1
    t = v
    for _ in range(12):
        t = X(T(X(X(U(t)))))
    assert f.equal(t, v)
    print("The scalar on the tensor is +1, so (U Y)^12 = 1.")


if __name__ == "__main__":
    verify()
