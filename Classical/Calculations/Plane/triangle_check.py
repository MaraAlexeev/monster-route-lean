# SPDX-License-Identifier: Apache-2.0
"""Checks for TriangleDimension.md and SevenMirrors.md. Standard Python only."""
from itertools import combinations, permutations, product

from two_frames import matchings, meet, near, nodes, points

if not __debug__:
    raise SystemExit("Run without -O so the checks are active.")

word = (0, 5, 2, 1, 4, 3)
shift = (1, -2, 1, -2, 1, 1)


def affine(v, moves):
    v = list(v)
    for i in moves:
        if i == 5:
            v[0], v[5] = v[5]+1, v[0]-1
        else:
            v[i], v[i+1] = v[i+1], v[i]
    return tuple(v)


def local():
    for v in [(0,)*6] + [tuple(int(i == j) for i in range(6)) for j in range(6)]:
        a, b, c, d, e, f = v
        assert affine(v, word) == (f+1, d, a, b-1, c, e)
        for m in (word, (0, 3, 2, 5, 4, 1)):
            delta = tuple(y-x for x, y in zip(v, affine(v, m*4)))
            assert sorted(delta) == sorted(shift)
            if m == word:
                assert delta == shift

    def mod_constants(v):
        return tuple((x-v[0]) % 3 for x in v)

    states = {mod_constants(v) for v in product(range(3), repeat=6) if sum(v) % 3 == 0}
    assert len(states) == 81
    assert len({tuple(mod_constants(tuple(v[i] for i in p)) for v in sorted(states))
                for p in permutations(range(6))}) == 720
    for v in states:
        assert mod_constants(affine(v, word*4)) == v
        for i in range(6):
            assert mod_constants(affine(v, (i,))) in states
            assert affine(v, (i, i)) == v
            for j in range(i):
                order = 3 if i-j in (1, 5) else 2
                assert affine(v, (i, j)*order) == v
    print("Affine word, 81 positions, 720 distinct linear permutations and all local relations passed.")


def play(v, moves):
    v = list(v)
    for i in moves:
        v[i] = (sum(v[j] for j in near[i])-v[i]) % 3
    return tuple(v)


basis = [tuple(int(i == j) for i in nodes) for j in nodes]


def control():
    for i in nodes:
        for j in range(i):
            order = 3 if i in near[j] else 2
            assert all(play(v, (i, j)*order) == v for v in basis)
            assert play(basis[i], (i, j)) != basis[i]
    triangles = set()
    for a, b, c in combinations(points, 3):
        if a in near[meet(b, c)]:
            continue
        h = (a, meet(a, b), b, meet(b, c), c, meet(c, a))
        triangles.add(frozenset(h))
        for z in near[h[-1]]-set(h):
            assert near[z] & set(h) == {h[-1]}
            y = play(basis[z], [h[i] for i in word]*4)
            assert tuple(y[i] for i in h) == (2, 1, 0, 2, 1, 0)
        t = (h[5],) + h[:5] + h[3::-1]
        assert all(play(v, t*3) == v for v in basis)
    assert len(triangles) == 234
    rings = set()
    for r in matchings():
        rings.add(frozenset(r))
        hub = meet(r[0], r[4])
        assert near[hub] & set(r) == {r[0], r[4], r[8]}
        for j in (0, 4, 8):
            assert frozenset((r+r)[j:j+5]+(hub,)) in triangles
        # Closing a path by conjugation gives displacement along its whole sum.
        path = r[:11] + r[9::-1]
        v = basis[r[0]]
        y = play(v, path)
        assert {i for i in nodes if v[i] != y[i]} == set(r[:11])
        assert y != play(v, (r[11],))
    assert len(rings) == 468
    print("Ternary control passed on 234 triangles and 468 rings. Zero rings deflate.")


def mirrors():
    # Exact complex arithmetic in Z[w], w^2 = -1-w, with an extra factor
    # 1/sqrt(3) on the last normal. An entry is represented by (a,b) = a+b*w.
    normals = [[(int(j == i)-int(j == i+1), 0) for j in range(6)] for i in range(5)]
    normals += [[(1, 0)] + [(0, 0)]*4 + [(0, -1)], [(1, 0)]*6]
    for i, v in enumerate(normals):
        for j, u in enumerate(normals):
            # Sum v times conjugate(u).
            x = sum(a*(c-d)+b*d for (a, b), (c, d) in zip(v, u))
            y = sum(b*c-a*d for (a, b), (c, d) in zip(v, u))
            edge = abs(i-j) == 1 or {i, j} == {0, 5}
            assert x*x-x*y+y*y == (4 if i == j else int(edge))*3**((i == 6)+(j == 6))

    swaps = {s: (i, i+1) for i, s in enumerate([0, 13, 1, 15, 12])}
    swaps.update({7: (4, 5), 16: (0, 6)})
    for s in swaps:
        assert near[s] & swaps.keys() == {j for j in swaps if len(set(swaps[j]) & set(swaps[s])) == 1}

    def signed(moves):
        x = list(range(1, 8))
        for s in moves:
            i, j = swaps[s]
            sign = -1 if s == 7 else 1
            x[i], x[j] = sign*x[j], sign*x[i]
        return x

    c = (15, 1, 13, 0, 12, 7)
    z = c*5
    assert signed(z) == [-1, -2, -3, -4, -5, -6, 7]
    assert signed(z+(16,)+z+(16,)) == [-1, 2, 3, 4, 5, 6, -7]
    assert signed((7, 12)) == [1, 2, 3, 4, -5, -6, 7]
    print("Exact seven-mirror Gram entries and the lost D6 sign inside D7 passed.")


if __name__ == "__main__":
    local()
    control()
    mirrors()
