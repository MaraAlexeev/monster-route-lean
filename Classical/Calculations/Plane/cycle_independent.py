# SPDX-License-Identifier: Apache-2.0
"""Second check of CycleFreedom.md §4. Run python3 -B cycle_independent.py.

Use the binary Pauli action from fromflag.py to match characters, then
propagate with Python integer bitsets. No spin or triality matrix is built.
"""
from collections import defaultdict
from itertools import combinations

import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")

V = range(2048)
assert f.representatives == list(V)


def partition(labels, minus=False):
    """Group M_d (or N_d for minus=True) by their signs on signed Paulis."""
    tests = []
    for x in labels:
        translation = x & f.m
        phase = (x >> 12) & f.m
        assert translation in (0, f.omega) and (phase & f.omega).bit_count() % 2 == 0
        # T_Omega acts negatively exactly on N. Include the central sign.
        flip = bool(x & f.Z) ^ (minus and translation == f.omega)
        tests.append((phase, flip))
    groups = defaultdict(list)
    for d in V:
        signature = tuple(((phase & d).bit_count() & 1) ^ flip for phase, flip in tests)
        groups[signature].append(d)
    assert len(groups) == 64 and all(len(group) == 32 for group in groups.values())
    return groups


def rectangles():
    """Find all triples of unprimed M, primed M and primed N index sets."""
    # A consists of T_Omega^u Z_t with t orthogonal to Omega. Its 4096
    # character lines are exactly the M and N spin vectors.
    A = [(t << 12) | r for t in range(4096) if (t & f.omega).bit_count() % 2 == 0
         for r in (0, f.omega)]
    positive = set(A)
    assert len(positive) == 4096
    moved = A
    data = []
    extra = []
    for j in range(1, 13):
        moved = [f.singer(x) for x in moved]
        # U^(13-j) gives the shift for U^(-j).
        q = f.omega
        for _ in range(13 - j):
            q = f.singer(q)
        assert ((q >> 12) & f.omega).bit_count() % 2 == 0
        t = q & f.m
        b = min(t, t ^ f.omega)
        assert b in V and b != 0
        common = [(x, y) for x, y in zip(A, moved) if y % f.Z in positive]
        assert len(common) == 64

        # For two character lines, tr(P Q) for their orthogonal projectors
        # is the squared inner product divided by the two squared norms.
        # Expand each projector as a character average over its group.
        # Only central Pauli products have nonzero trace. Thus tr(P Q) is
        # 1/4096 times the sum of sign products on the common labels. This
        # is 64/4096 in F_3 for matching signs and zero otherwise.
        before, after = zip(*common)
        D = partition(after)  # include the sign from rotating each label
        E = partition(before)
        F = partition(before, minus=True)
        assert D.keys() == E.keys() == F.keys()
        blocks = [(D[key], E[key], F[key]) for key in D]
        assert all({g ^ b for g in right} == set(right) for _, _, right in blocks)
        if E == F:
            extra.append(b)
        data.append((b, blocks))
    assert len(extra) == 9
    return data, extra


def propagate(data, extra):
    """Store one bit for each position pair still unresolved at d."""
    pairs = list(combinations(range(24), 2))
    separates = []
    for d in V:
        word = f.code[d]
        separates.append(sum(1 << k for k, (i, j) in enumerate(pairs)
                             if ((word >> i) ^ (word >> j)) & 1))
    remaining = [(1 << len(pairs)) - 1] * len(V)
    remaining[0] = 0  # F_0 B^T is the identity by the definition of B.
    known = set()
    offsets = {0, *extra} | {1 << (i - 1) for i in f.infty}
    assert len(offsets) == 13
    history = []
    while True:
        # Equation (1) in its two directions.
        for e in V:
            if any(remaining[e ^ h] & separates[e] == 0 for h in offsets):
                known.add(e)
        for e in known:
            for h in offsets:
                remaining[e ^ h] &= ~separates[e]

        # Equation (2) for every full pair of neighbor sets.
        for b, blocks in data:
            for _, E, F in blocks:
                mask_known = any(remaining[e] & separates[b] == 0 for e in E)
                product_known = any(g in known and (g ^ b) in known for g in F)
                if mask_known or product_known:
                    for e in E:
                        remaining[e] &= ~separates[b]
                    for g in F:
                        if g in known:
                            known.add(g ^ b)
        counts = sum(bits.bit_count() for bits in remaining), len(known)
        if history and counts == history[-1]:
            return history
        history.append(counts)


def run():
    data, extra = rectangles()
    print("Paired character rectangles", sum(len(blocks) for _, blocks in data))
    print("Additional neighbors", extra)
    history = propagate(data, extra)
    for counts in history:
        print("Undetermined pairs, known K", *counts)
    assert history == [(227627, 158), (5912, 2048), (0, 2048)]
    print("All 276 position pairs separated in every one of 2048 blocks.")


if __name__ == "__main__":
    run()
