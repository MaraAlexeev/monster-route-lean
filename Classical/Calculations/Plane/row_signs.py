# SPDX-License-Identifier: Apache-2.0
"""Small exact checks for RowSigns.md. No second move is loaded or applied."""
from collections import Counter
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")


def classes():
    """A dodecad class has only the 24 singleton symbols on the even side."""
    infinity = f.points(f.infty)
    digits = [f.points({i}) for i in sorted(f.infty)]
    assert f.representatives == list(range(2048))
    regular = {d for d in f.representatives if f.code[d].bit_count() == 12}
    sizes = Counter(min(q & f.m, (q & f.m) ^ f.omega) for q, *_ in f.short)
    sizes[0] += 300
    assert {d for d, n in sizes.items() if n == 24} == regular
    assert {22, 23} <= regular and 22 ^ 23 == digits[0]

    profile = Counter()
    covered = set()
    for base in f.representatives:
        if base & infinity:
            continue
        cube = {base ^ k for k in f.span(digits)}
        counts = tuple(sum(d in regular and (d & infinity).bit_count() % 2 == p
                           for d in cube) for p in range(2))
        profile[counts] += 1
        if all(counts):
            covered |= cube
    print("Regular classes by cube parity", dict(sorted(profile.items())))
    assert (len(regular), len(covered), len(covered & regular)) == (1288, 1872, 1242)
    print("Classes with product one", len(covered), "of 2048")
    print("Forced singleton spaces there", len(covered & regular), "of 2048")
    seeds = {11, 15, 22, 26, 267, 278, 287, 290}
    assert seeds <= covered & regular
    assert {d & infinity for d in seeds} == set(f.span(digits))
    # Any eight of the nine affine rows span all affine offsets modulo Omega.
    triples = {(i-1, j-1) for i in f.infty for j in f.infty if i < j}
    for omit in f.affine:
        mask = f.points(f.affine - {omit})
        assert mask ^ f.points({omit}) == f.omega
        same = {(i, j) for i, j in f.pairs if not ((f.single[i] ^ f.single[j]) & mask)}
        assert same == triples
    print("Each infinity pattern occurs. Every choice of eight leaves just one triple.")


def rotation():
    """The sum of the 13 powers is zero and the support graph is connected."""
    R = f.lattice() % 3  # the integral lift 4R reduces to R
    I = np.eye(24, dtype=np.int64)
    total, power = np.zeros_like(I), I
    label = f.omega
    for j in range(13):
        a = label & f.m
        assert (a in (0, f.omega)) == (j == 0)
        assert ((label >> 12) & f.omega).bit_count() % 2 == 0
        total = (total + power) % 3
        power = (power @ R) % 3
        label = f.singer(label)
    assert label == f.omega and np.array_equal(power, I)
    assert not total.any()
    ordinary = {i for i in range(24) if i + 1 not in f.infty}
    seen = {min(ordinary)}
    for _ in range(20):
        seen |= {i for i in ordinary if any(R[k, i] for k in seen)}
    assert seen == ordinary
    block = R[np.ix_([1, 3, 9], [0, 2, 8])]
    assert np.array_equal(block, (2 * np.ones((3, 3), dtype=int) - np.eye(3, dtype=int)) % 3)
    print("All 12 rotated shifts nonzero modulo Omega")
    print("Power sum zero, 21 positions connected, remaining 3 by 3 minor verified")


if __name__ == "__main__":
    classes()
    rotation()
