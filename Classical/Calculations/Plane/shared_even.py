# SPDX-License-Identifier: Apache-2.0
"""Checks for SharedEven.md. Python 3.10+, NumPy, even_stars.py, fromflag.py."""
from collections import defaultdict
from itertools import combinations

import numpy as np

from even_stars import (D, I, bin_id, chi, frames, multiplicities, n, regular,
                        s0, singleton, tables, turn)

if not __debug__:
    raise RuntimeError("Enable assertions")

# Only the characters on point pairs avoiding zero are initially available.
# In our convention forgetting point zero identifies chi and chi ^ 4095.
merged = np.minimum(chi, chi ^ 4095)
all_stars = sum(s0[turn[i]] << i for i in range(13))
extra = {}
for j in I:
    a, b = sorted(set(frames[j]) - {0, (-j) % 13})
    extra[j] = s0[turn[a]] + 2 * s0[turn[b]]


def surviving(points, j, four):
    """Inspect readings on N=D-j, normalized at one point off N.

    Ignore the bit at zero in both tests. Only the three leaves are used.
    """
    groups = defaultdict(dict)
    for t in points:
        pattern, v = tables[j][t]
        # Local point zero is least significant. Merged readings never need it.
        groups[pattern][v] = t
    left = set(points)
    for pattern, group in groups.items():
        if four:
            signatures = {min(v >> 1, (v >> 1) ^ 7) for v in group}
            if len(signatures) < 4:
                left.difference_update(group.values())
                continue
        for i, k in combinations(range(1, 4), 2):
            first, second = 1 << i, 1 << k
            mask = first | second
            both = {v & mask for v in group}
            if (first in both) != (second in both):
                left.difference_update(t for v, t in group.items()
                                       if v & mask in (first, second))
    return left


def prune(initial, sign, defining=None):
    """Upper bound on coefficient support for one discrepancy or their intersection."""
    live = initial & (s0 == sign)
    while True:
        size = live.sum()
        for j in I:
            parts = range(4) if defining == j else [None]
            four = sign == 0 and (defining is None or defining == j)
            for a in parts:
                part = live if a is None else live & (extra[j] == a)
                keep = surviving(set(merged[part]), j, four)
                live &= ~part | np.isin(merged, list(keep))
        if live.sum() == size:
            return live


def first_phase():
    """Find the joint negative support without assuming a full p-character action."""
    known = regular.copy()
    joint = np.ones(n+1, bool)
    print("Known before, common support, known after")
    for _ in range(50):
        # Relative to D-j a label is taken back by U^(-j).
        hit = np.logical_or.reduce([known[turn[(-j) % 13]] for j in D])
        for j in I:
            joint &= prune(~hit, 0, j) | prune(~hit, 1, j)
        joint = prune(joint, 0) | prune(joint, 1)
        blocked = np.unique(bin_id[~singleton & joint])
        new = known | (singleton & ~np.isin(bin_id, blocked))
        print(int(known.sum()), int(joint.sum()), int(new.sum()))
        if np.array_equal(known, new):
            break
        known = new
    assert set(np.flatnonzero(joint)) == {552, 744, 7336}
    assert set(all_stars[joint]) == {1 | (1 << j) for j in I}
    shadows = [set(turn[j][joint]) for j in range(13)]
    assert len(set.union(*shadows)) == 39
    for i in I:
        assert singleton[turn[(-i) % 13][joint]].all()


if __name__ == "__main__":
    multiplicities()
    first_phase()
