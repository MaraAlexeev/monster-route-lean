# SPDX-License-Identifier: Apache-2.0
"""Certificates for CalculatedSign.md. Requires Python 3.10+, NumPy, fromflag.py."""
from collections import Counter
from functools import lru_cache

import numpy as np

import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")

infinity = (1, 3, 9)
offset = f.span([f.points({i}) for i in infinity])
infinity_mask = offset[-1]
regular = {d for d in f.representatives if f.code[d].bit_count() == 12}


def good(d):
    return {a.bit_count() % 2 for a in offset if (d ^ a) in regular} == {0, 1}


def character(q):
    return sum(1 << (i-1) for i in f.both if f.mul(q, f.point(i)) != f.mul(f.point(i), q))


entries = []
for q, *_ in f.short:
    b = q & f.m
    d = min(b, b ^ f.omega)
    chi = character(q)
    assert all(((d >> (i-1)) & 1) == (f.mul(q, f.star(i)) != f.mul(f.star(i), q))
               for i in infinity)
    entries.append((chi, d))


def even_certificate():
    spectrum = {(chi, d & infinity_mask) for chi, d in entries}
    start = [i for i, (chi, _) in enumerate(entries) if chi == 2167]
    assert len(start) == 12
    current = start
    excluded = set()
    for turn in range(4):
        if turn in (0, 1, 3):
            sig = [entries[i] for i in current]
            assert all(good(d) for chi, d in sig)
            w, = {chi for chi, _ in sig}
            assert w == {0: 2167, 1: 3012, 3: 753}[turn] and (w ^ 1) != 0
            missing = [i for i, (_, d) in enumerate(sig) if (w ^ 1, d & infinity_mask) not in spectrum]
            print("turn", turn, "character", w, "excluded indices", missing)
            excluded.update(missing)
        current = [int(f.perm[i]) for i in current]
    assert excluded == set(range(12))


def reading(chi):
    # p_12, then p_12 p_i for i = 1, 3, 9.
    a = chi >> 11
    return a + sum((a ^ ((chi >> (i-1)) & 1)) << k for k, i in enumerate(infinity, 1))


def row(u, j):
    return sum(((u >> (j ^ b)) & 1) << k for k, b in enumerate((0, 1, 2, 4)))


def tensor_certificate():
    cube = [122 ^ a for a in offset]
    assert good(122)
    reg = [j for j, d in enumerate(cube) if d in regular]
    assert reg == [1, 2, 5, 6, 7]
    bins = [Counter() for _ in cube]
    for chi, d in entries:
        if d in cube:
            bins[cube.index(d)][reading(chi)] += 1
    assert [sum(b.values()) for b in bins] == [88, 24, 24, 88, 88, 24, 24, 24]
    # At irregular vertices we use only support, never exact multiplicity.
    masks = [u for u in range(256) if all(bins[j][row(u, j)] for j in range(8))]
    assert len(masks) == 54
    keys = [(j, m) for j in reg for m in sorted(bins[j])]
    start = tuple(bins[j][m] for j, m in keys)
    uses = {u: tuple(keys.index((j, row(u, j))) for j in reg) for u in masks}
    options = [[u for u in masks if i in uses[u]] for i in range(len(keys))]

    @lru_cache(None)
    def counts(left):
        if not any(left):
            return {0}
        # Every completion must cover the chosen nonempty bin at least once.
        def live(i):
            return [u for u in options[i] if all(left[k] for k in uses[u])]
        choices = min((live(i) for i, n in enumerate(left) if n), key=len)
        ans = set()
        for u in choices:
            rest = list(left)
            for k in uses[u]:
                rest[k] -= 1
            ans.update(a + int(u.bit_count() % 2 == 0) for a in counts(tuple(rest)))
        return ans

    ranks = counts(start)
    assert ranks == {0, 8}
    R = f.lattice() % 3
    power = np.eye(24, dtype=np.int64)
    total = np.zeros_like(R)
    for _ in range(13):
        total += power
        power = (power @ R) % 3
    assert np.array_equal(power, np.eye(24)) and not (total % 3).any()
    assert {a for a in ranks if a % 3 == 0} == {0}
    print("cube", cube, "masks", len(masks), "states", counts.cache_info().currsize)
    print("possible plus ranks", sorted(ranks), "after rotation [0]")


if __name__ == "__main__":
    even_certificate()
    tensor_certificate()
