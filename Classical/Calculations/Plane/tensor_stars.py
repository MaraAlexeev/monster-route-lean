# SPDX-License-Identifier: Apache-2.0
"""Finite certificate for TensorStars.md. Run with calculated_sign.py and fromflag.py."""
from collections import Counter

import numpy as np

import calculated_sign as c
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")

I = c.infinity
bins = [Counter() for _ in f.representatives]
for chi, d in c.entries:
    bins[d][c.reading(chi)] += 1
bins[0][0] += 300
assert sum(sum(b.values()) for b in bins) == 98580
cases = {98: ([4, 5, 6], 24), 122: ([1, 2, 5, 6, 7], 31), 248: ([2, 3, 4, 5, 7], 31)}


def derivative(u, i):
    # Face through 000 perpendicular to cube axis i.
    return sum(u >> a & 1 for a in range(8) if not (a >> i & 1)) % 2


def implied(rows, targets):
    # All target values count a subset of 24, so zero mod 29 means zero.
    A = np.array(rows + targets, dtype=np.int64) % 29
    pivot = 0
    for col in range(A.shape[1]):
        candidates = np.flatnonzero(A[pivot:len(rows), col])
        if not len(candidates):
            continue
        k = pivot + int(candidates[0])
        A[[pivot, k]] = A[[k, pivot]]
        row = A[pivot] * pow(int(A[pivot, col]), -1, 29) % 29
        A[pivot+1:] = (A[pivot+1:] - A[pivot+1:, col:col+1] * row) % 29
        pivot += 1
    return [not a.any() for a in A[len(rows):]]


def known_cubes():
    known = {i: set() for i in I}
    for b, (regular, count) in cases.items():
        ds = [b ^ h for h in c.offset]
        masks = [u for u in range(256) if u.bit_count() % 2 and
                 all(bins[d][c.row(u, j)] for j, d in enumerate(ds))]
        assert [j for j, d in enumerate(ds) if d in c.regular] == regular
        assert len(masks) == count
        rows = [[int(c.row(u, j) == r) for u in masks] + [m]
                for j, d in enumerate(ds) if d in c.regular
                for r, m in sorted(bins[d].items())]
        targets = [[derivative(u, i) for u in masks] + [0] for i in range(3)]
        for i, forced in zip(I, implied(rows, targets)):
            if forced:
                known[i].add(b)
    return known


def turn(m, j):
    # Rotation by j subtracts j from each 13-bit position. Renormalize bit 0.
    def bit(i):
        return m >> (i-1) & 1 if i else 0
    return f.points(i for i in f.both if bit((i+j) % 13) != bit(j % 13))


def check():
    seeds = known_cubes()
    print("Certified cubes", {i: sorted(a) for i, a in seeds.items()})
    assert seeds == {1: {98, 122}, 3: {98, 122, 248}, 9: {248}}
    # Fibre 126 belongs to a certified cube in each of the three frames.
    assert [turn(126, 1-i) for i in I] == [126, 504, 508]
    assert [turn(126, 1-i) & f.omega for i in I] == [122, 248, 248]
    # The three lines where 1 is a nonanchor miss three points.
    covered = {(a+1-i) % 13 for i in I for a in f.D}
    missing = set(range(13)) - covered
    assert missing == {2, 4, 10}
    assert turn(98, 2) == 4071
    mask = f.points(missing)
    assert [m & mask for m in (98, 4071, 126)] == [
        f.points({2}), f.points({2, 10}), f.points({2, 4})]
    # The three-edge detour around the square at 4.
    second = f.points({3, 5, 11})
    assert 4 & mask == 0 and 6 & mask == f.points({2})
    assert 4 & second == 5 & second == f.points({3})
    print("Common fibre 126. Missing points 2, 4, 10. Square 4 -> 6 -> 7 -> 5.")


def anchor():
    # Original labels in W_91. Bring each back to the native frame of D-j.
    assert 91 in c.regular
    pre = np.argsort(f.perm)
    labels = np.array([k for k, (_, d) in enumerate(c.entries) if d == 91])
    assert len(labels) == 24
    assert [f.short[k][-1] for k in labels] == list(range(24))
    covered = set()
    for j in range(1, 10):
        labels = pre[labels]
        if j in I:
            new = {i for i, k in enumerate(labels) if c.entries[k][1] in c.regular} - covered
            print("turn", j, "new positions", sorted(new))
            covered.update(new)
    assert covered == set(range(24))


if __name__ == "__main__":
    check()
    anchor()
