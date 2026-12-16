# SPDX-License-Identifier: Apache-2.0
"""Finite part of Gauge.md. Run python3 -B gauge.py with NumPy and fromflag.py."""
from itertools import combinations
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


R = f.lattice() % 3
A = [np.eye(24, dtype=np.int64)]
for j in range(13):
    A.append(A[-1] @ R % 3)
assert np.array_equal(A.pop(), A[0])
D = [set(np.flatnonzero(np.count_nonzero(a, axis=1) == 16).tolist()) for a in A]
for j in range(1, 13):
    assert len(D[j]) == 16
    for i in D[j]:
        assert set(np.flatnonzero(A[j][i])) == D[-j]


def large_block(j, preimage, g):
    # Each active W_(d,i) is W_(e,k) in the rotated frame.
    p = (preimage[-49152:] - (98280 - 49152)).reshape(2048, 24)
    source, target = sorted(D[j]), sorted(D[-j])
    d = next(t for t in range(2048) if (p[t, target] >= 0).all())
    # One inactive reverse test per off-block entry.
    columns = set()
    for h in range(2048):
        if len(columns) == 16:
            break
        for i in target:
            v = int(p[h, i])
            if v < 0:
                continue
            e, k = divmod(v, 24)
            if k in columns:
                continue
            assert k in D[j]
            rows = np.flatnonzero(g[e]).tolist()
            for l in set(range(24)) - D[-j]:
                assert any(p[t, l] < 0 for t in rows)
            columns.add(k)
    assert columns == D[j]

    # The active tests all have the same k. The same 32 t work for every i.
    matches = [divmod(int(p[d, i]), 24) for i in target]
    assert len({k for e,k in matches}) == 1
    groups = {tuple(np.flatnonzero(g[e]).tolist()) for e,k in matches}
    assert len(groups) == 1
    rows, = groups
    assert len(rows) == 32
    reached = set()
    for t in rows:
        for l in target:
            u, r = divmod(int(p[t, l]), 24)
            assert u >= 0 and g[u, d] != 0
            reached.add(r)
    assert reached == D[j]
    print('Power', j, 'code row', d, 'common output coordinate', matches[0][1]+1,
          'reverse rows', len(reached))


def first_check():
    spin = f.spin()
    V = np.zeros((4096, 2048), dtype=np.float32)
    h = np.arange(2048)
    V[h, h] = V[h ^ f.omega, h] = 1
    p = np.arange(98280)
    for j in range(1, 7):
        p = f.perm[p]
        V = f.trits(spin(V))
        # Each spin update has integer sums of size at most 128.
        g = ((V[h] + V[h ^ f.omega]) % 3).T
        large_block(j, np.argsort(p), g)


def agreement():
    # Use coordinate 1 (zero-based index 0) to fix the sign of each pattern.
    assert all(0 in D[j] for j in range(1, 13))
    table = {}
    for j, k in combinations(range(1, 13), 2):
        I = sorted(D[j] & D[k])
        assert len(I) == 12 and I[0] == 0
        N = np.stack([A[-j][s, I] * A[k][I, t]
                      for s in D[-j] for t in D[-k]
                      if (s in D[k-j]) != (t in D[j-k])])
        choices = (np.arange(2048)[:, None] >> np.arange(11)) & 1
        choices = np.column_stack([np.zeros(2048, dtype=int), choices])
        ok = choices[((N @ (1-2*choices).T) % 3 == 0).all(axis=0)]
        assert len(ok) == 4 and (ok[0] == 0).all()
        table[j,k] = table[k,j] = [sum(1 << i for i,b in zip(I, choice) if b)
                                   for choice in ok]
    # Independent simultaneous test, with the original lists, no iteration.
    for j,k in combinations(range(1, 13), 2):
        remaining = table[j,k]
        for h in set(range(1, 13)) - {j,k}:
            mask = sum(1 << i for i in (D[j] & D[k] & D[h]))
            allowed = {(b ^ c) & mask for b in table[j,h] for c in table[h,k]}
            remaining = [t for t in remaining if (t & mask) in allowed]
        assert remaining == [0]
    print('66 pairs, four normalized patterns per pair, one after triple comparisons.')
    coverage = [sum(s in D[-j] and t in D[-j-1] for j in range(1, 12))
                for s in range(24) for t in range(24)]
    assert min(coverage) > 0
    print('All 576 entries recovered. Minimum coverage', min(coverage))


if __name__ == '__main__':
    first_check()
    agreement()
