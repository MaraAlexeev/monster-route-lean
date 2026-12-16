# SPDX-License-Identifier: Apache-2.0
"""Finite checks for EvenStars.md. Python 3.10+, NumPy, fromflag.py."""
from collections import Counter, defaultdict
from itertools import combinations

import numpy as np

import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")

I = (1, 3, 9)
assert set(I) == f.infty
offsets = f.span([f.points({i}) for i in I])
inf = offsets[-1]
D = {0, *I}
assert f.D == D
frames = {j: tuple(sorted((i-j) % 13 for i in D)) for j in I}
assert all(0 in N for N in frames.values())

# A dummy symbol at the end represents the whole symmetric space.
n = len(f.short)
labels = [q for q, *_ in f.short] + [0]
singleton = np.array([shape == "single" for _, shape, *_ in f.short] + [False])
perm = np.append(f.perm, n)
turn = [np.arange(n+1)]
for _ in range(13):
    turn.append(perm[turn[-1]])
assert np.array_equal(turn[13], turn[0])


def bit(q, generator):
    return int(f.mul(q, generator) != f.mul(generator, q))


chi = np.array([sum(bit(q, f.point(i)) << (i-1) for i in f.both) for q in labels])
s0 = np.array([bit(q, f.star(0)) for q in labels])
block = np.array([min(q & f.m, (q & f.m) ^ f.omega) for q in labels])
regular = np.array([f.code[d].bit_count() == 12 for d in block])
bin_id = block * 4096 + chi
assert n == 98280 and singleton.sum() == 49152 and regular.sum() == 30912
assert not (regular & ~singleton).any()
assert all((a & f.omega) in (d & f.omega, (d ^ f.omega) & f.omega)
           for a, d in zip(chi, block))
assert all((s0[r] ^ (int(block[r]) & inf).bit_count() % 2) == singleton[r]
           for r in range(n+1))


def reading(a):
    """Signs of p12 and p12 p_i in the order 1,3,9."""
    c = a >> 11
    return c | sum((c ^ (a >> (i-1) & 1)) << k for k, i in enumerate(I, 1))


def window(u, vertex):
    return sum((u >> (vertex ^ step) & 1) << k for k, step in enumerate((0, 1, 2, 4)))


def allowed(u):
    return u.bit_count() % 2 == 1 and all(
        sum(u >> v & 1 for v in range(8) if not v & direction) % 2 == 0
        for direction in (1, 2, 4))


def multiplicities():
    """Recover each vertex's p-readings from just one regular vertex."""
    words = [u for u in range(256) if allowed(u)]
    assert len(words) == 16
    decode = [{window(u, v): u for u in words} for v in range(8)]
    assert all(len(table) == 16 for table in decode)
    counts = [Counter() for _ in f.representatives]
    for r in np.flatnonzero(singleton):
        counts[block[r]][reading(int(chi[r]))] += 1
    checked = 0
    for base in f.representatives:
        if base & inf:
            continue
        cube = [base ^ offset for offset in offsets]
        v = next(k for k, d in enumerate(cube) if f.code[d].bit_count() == 12)
        strings = [decode[v][w] for w in counts[cube[v]].elements()]
        assert len(strings) == 24
        for j, d in enumerate(cube):
            assert Counter(window(u, j) for u in strings) == counts[d]
            checked += 1
    assert checked == 2048
    print("Point multiplicities agree at all", checked, "vertices")


def layout(N, a):
    """Normalize at one outside point, then read the outside and inside bits."""
    b = next(i for i in f.both if i not in N)
    bits = a << 1  # bit zero is initially zero
    if bits >> b & 1:
        bits ^= (1 << 13) - 1
    outside = bits & ~sum(1 << i for i in N)
    local = sum((bits >> i & 1) << k for k, i in enumerate(N))  # 0 then three leaves
    return outside, local


tables = {j: [layout(N, a) for a in range(4096)] for j, N in frames.items()}


def reduce_support(possible, defining=None):
    """Greatest remaining support. defining is supplied only for s0=+."""
    live = set(possible)
    while True:
        old = len(live)
        for j, table in tables.items():
            groups = defaultdict(dict)
            for a in live:
                outside, v = table[a]
                groups[outside][v] = a
            for group in groups.values():
                if j == defining:
                    # In the defining D4 the three leaves are the last three bits.
                    readings = {min(v >> 1, (v >> 1) ^ 7) for v in group}
                    if len(readings) < 4:
                        live.difference_update(group.values())
                        continue
                for i, k in combinations(range(4), 2):
                    first = 1 << i
                    second = 1 << k
                    # Both ordered unequal readings must occur, or neither.
                    mask = first | second
                    readings = {v & mask for v in group}
                    if (first in readings) != (second in readings):
                        live.difference_update(a for v, a in group.items()
                                              if (v & mask) in (first, second))
        if len(live) == old:
            return live


def solve():
    known = regular.copy()
    marked = np.zeros(n+1, dtype=bool)
    while True:
        # D-j is obtained by turning D by U^j. Undo that turn on the label.
        marks = marked | np.any([known[turn[(-j) % 13]] for j in D], axis=0)
        plus = set(chi[~marks & (s0 == 0)])
        minus = set(chi[~marks & (s0 == 1)])
        # Keep a character if ANY of the three nonanchor choices can still use it.
        plus = set().union(*(reduce_support(plus, j) for j in I))
        minus = reduce_support(minus)
        marks |= ~((np.isin(chi, list(plus)) & (s0 == 0)) |
                   (np.isin(chi, list(minus)) & (s0 == 1)))
        # In a bin free of unmarked nonsingletons, the whole singleton part is forced.
        blocked = np.unique(bin_id[~singleton & ~marks])
        new = known | (singleton & ~np.isin(bin_id, blocked))
        if np.array_equal(new, known) and np.array_equal(marks, marked):
            break
        print(int(known.sum()), len(plus), len(minus), int(marks[:n].sum()),
              int(marks[n]), int(new.sum()))
        known, marked = new, marks
    assert marked[n]
    residual = set(np.flatnonzero(~marked).tolist())
    assert residual == {552, 744, 7336}
    return residual


def finish(residual):
    seen = set()
    for j in range(13):
        rotated = {int(turn[j][r]) for r in residual}
        assert not seen.intersection(rotated)
        seen.update(rotated)
        for r in rotated:
            assert chi[r] == 0
            negative = {i for i in range(13) if bit(labels[r], f.star(i))}
            assert (-j) % 13 in negative and len(negative) == 2
            assert negative <= {(i-j) % 13 for i in D}
    assert {tuple(i for i in range(13) if bit(labels[r], f.star(i))) for r in residual} == {
        (0, 1), (0, 3), (0, 9)}
    assert all((i + j) % 13 not in D for i in I for j in I)
    assert len(seen) == 39
    assert all(singleton[turn[-j % 13][r]] for r in residual for j in I)
    print("Residual at point zero", sorted(residual))
    print("All 13 residual triples are disjoint")


if __name__ == "__main__":
    multiplicities()
    print("known-before  plus  minus  marked-short  marked-symmetric  known-after")
    finish(solve())
