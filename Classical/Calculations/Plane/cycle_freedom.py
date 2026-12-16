# SPDX-License-Identifier: Apache-2.0
"""Finite checks for CycleFreedom.md. Run python3 -B cycle_freedom.py.

Only fromflag.py and NumPy are required. No triality matrix, precomputed
assignment of cycles, reference Monster or group-order data enter the closure.
"""
from collections import defaultdict
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")

V = range(2048)
assert f.representatives == list(V)
I = tuple(f.points({i}) for i in sorted(f.infty))



def frames():
    """w^{U^j} = signed Pauli with translation a_j modulo Omega."""
    r = f.omega
    shifts = []
    for j in range(13):
        assert not ((r >> 12) & f.omega).bit_count() % 2  # commutes with w
        t = r & f.m
        shifts.append(min(t, t ^ f.omega))
        r = f.singer(r)
    assert r == f.omega and shifts[0] == 0 and 0 not in shifts[1:]
    return shifts


def overlaps(shifts):
    """Nonzero spin products of M_d with M_e S^j and N_f S^j."""
    act = f.spin()
    es = np.arange(2048)
    columns = []
    for sign in (1, -1):
        t = np.zeros((4096, 2048), dtype=np.float32)
        t[es, es] = 1
        t[es ^ f.omega, es] = sign
        columns.append(t)
    data = []
    extra = []
    for j in range(1, 13):
        supports = []
        for k in (0, 1):
            # act applies the spin lift to each column. Its Walsh sums have
            # at most 64 terms of absolute value <= 2 before each reduction.
            columns[k] = f.trits(act(columns[k]))
            gram = (columns[k][es] + columns[k][es ^ f.omega]) % 3
            groups = defaultdict(list)
            for d, row in enumerate(gram):
                groups[tuple(np.flatnonzero(row).tolist())].append(d)
            assert len(groups) == 64
            assert len(set().union(*groups)) == 2048
            assert all(len(E) == len(D) == 32 for E, D in groups.items())
            supports.append({tuple(D): E for E, D in groups.items()})
        M, N = supports
        assert M.keys() == N.keys()
        b = shifts[-j]
        E = np.array([M[D] for D in M])
        F = np.array([N[D] for D in M])
        assert np.array_equal(np.sort(F ^ b, axis=1), F)
        if np.array_equal(E, F):
            extra.append(b)
        data.append((b, E, F))
    assert len(extra) == 9
    print("Frames", shifts[1:])
    print("Paired spin rectangles", 64 * len(data), "each 32 by 32")
    print("Additional neighbors", extra)
    return data, extra


def closure(data, extra):
    """Separate pairs of positions in each of 2048 orthogonal matrices.

    unknown[d,k] means that the k-th off-diagonal pair has not yet
    been forced to vanish in F_d B^T. A mask can be used whenever it
    distinguishes none of the pairs that are still unresolved.
    """
    separates = np.array([[bool((f.code[t] >> i ^ f.code[t] >> j) & 1)
                           for i, j in f.pairs] for t in V])
    idx = np.arange(2048)
    neighbors = [0, *I, *extra]
    unknown = np.ones((2048, len(f.pairs)), dtype=bool)
    unknown[0] = False  # B=F_0 by definition
    known = np.zeros(2048, dtype=bool)
    while True:
        old = unknown.sum(), known.sum()
        for h in neighbors:
            known |= ~np.any(unknown[idx ^ h] & separates, axis=1)
        for h in neighbors:
            unknown[idx[known] ^ h] &= ~separates[known]
        for b, E, F in data:
            sign_ok = ~np.any(unknown & separates[b], axis=1)
            active = sign_ok[E].any(axis=1) | (known[F] & known[F ^ b]).any(axis=1)
            unknown[E[active]] &= ~separates[b]
            ff = F[active]
            known[ff ^ b] |= known[ff]
        size = unknown.sum(), known.sum()
        if size == old:
            break
        print("Undetermined pairs, known K", *size)
    return unknown, known


def run():
    data, extra = overlaps(frames())
    unknown, known = closure(data, extra)
    assert known.all() and not unknown.any()
    print("All 276 position pairs separated in every one of 2048 blocks.")


if __name__ == "__main__":
    run()
