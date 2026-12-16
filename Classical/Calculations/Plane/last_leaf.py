# SPDX-License-Identifier: Apache-2.0
"""Check support for LastLeaf.md. Run alongside even_stars.py, Python 3.10+, NumPy."""
from collections import Counter, defaultdict
from itertools import combinations

import numpy as np

from even_stars import D, I, chi, frames, s0, singleton, tables, turn

if not __debug__:
    raise RuntimeError("Enable assertions")

stars = sum(s0[turn[i]] << i for i in range(13))
keys = (chi << 13) | stars
hit = np.logical_or.reduce([singleton[turn[(-j) % 13]] for j in D])
extra = {}
outside = {}
for j in I:
    a, b = sorted(set(frames[j]) - {0, (-j) % 13})
    extra[j] = s0[turn[a]] + 2 * s0[turn[b]]
    outside[j] = np.array(tables[j])[chi, 0]


def surviving(points, j, four, ambiguous):
    """Test the three leaves, adding zero only where its reading is determined."""
    groups = defaultdict(dict)
    for t in points:
        pattern, v = tables[j][t]
        groups[pattern][v] = t
    left = set(points)
    for pattern, group in groups.items():
        if four:
            signatures = {min(v >> 1, (v >> 1) ^ 7) for v in group}
            if len(signatures) < 4:
                left.difference_update(group.values())
                continue
        start = 1 if pattern in ambiguous else 0
        for i, k in combinations(range(start, 4), 2):
            first, second = 1 << i, 1 << k
            mask = first | second
            both = {v & mask for v in group}
            if (first in both) != (second in both):
                left.difference_update(t for v, t in group.items()
                                       if v & mask in (first, second))
    return left


def prune(sign, defining):
    """Upper bound on the support of one discrepancy after t=w."""
    live = ~hit & (s0 == sign)
    while True:
        size = live.sum()
        # Opposite values at zero with all other readings equal.
        possible = live & np.isin(keys ^ (4095 << 13), keys[live])
        for j in I:
            four = sign == 0 and defining == j
            for a in range(4):
                part = live & (extra[j] == a)
                ambiguous = set(outside[j][part & possible])
                keep = surviving(set(chi[part]), j, four, ambiguous)
                live &= ~part | np.isin(chi, list(keep))
        if live.sum() == size:
            return live


def check(j):
    assert not prune(1, j).any()
    live = prune(0, j)
    assert live.sum() == 121
    # Normalize off D-j. The bit for zero is the low bit.
    counts = Counter(tables[j][t] for t in chi[live])
    assert all(pattern == 0 for pattern, v in counts)
    row = [counts[(0, v)] for v in range(16)]
    print("D minus", j, row)
    assert row == [19, 18, 6, 0, 6, 0, 10, 0, 6, 0, 10, 0, 10, 0, 18, 18]
    assert not (live & (chi == 4095) & (stars == 0)).any()
    assert len(set(stars[live & (chi == 0)])) == 19


if __name__ == "__main__":
    for j in I:
        check(j)
