# SPDX-License-Identifier: Apache-2.0
"""Reproduce the plane, permutations and negative controls in TwoFrames.md.

Standard Python only. These finite checks supplement the path argument.
They do not decide equality of arbitrary words in a Coxeter quotient.
"""
from collections import Counter
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

points, lines, nodes = range(13), range(13, 26), range(26)
near = [{j for j in nodes if (i < 13) != (j < 13)
         and (i+j) % 13 in (0, 1, 3, 9)} for i in nodes]


def meet(a, b):
    v, = near[a] & near[b]
    return v


def ring(p):
    c = tuple(x for i, a in enumerate(p)
              for x in (a, meet(a, p[(i+1) % 6])))
    assert len(set(c)) == 12
    for i, v in enumerate(c):
        assert near[v] & set(c) == {c[i-1], c[(i+1) % 12]}
    return c


def matchings():
    """Two triples, with a bijection between them."""
    for l, m in combinations(lines, 2):
        o = meet(l, m)
        a, c, u = sorted(near[l] - {o})
        for d, v, b in permutations(sorted(near[m] - {o})):
            # Omit ad, cv, ub. The remaining cycle is abcduv.
            yield ring((a, b, c, d, u, v))


def enumerate_paths(path):
    """Independently search the graph. No assumptions on alternating triples."""
    if len(path) == 12:
        if path[1] < path[-1] and path[0] in near[path[-1]]:
            yield path
        return
    for v in near[path[-1]] - set(path):
        if v > path[0] and not near[v].intersection(path[1 if len(path)==11 else 0:-1]):
            yield from enumerate_paths(path + (v,))


def frames():
    for a, b, c, d in permutations(points, 4):
        if any(k in near[meet(i, j)] for i, j, k in combinations((a, b, c, d), 3)):
            continue
        l, m = meet(a, c), meet(b, d)
        o = meet(l, m)
        u, = near[l] - {a, c, o}
        v, = near[m] - {b, d, o}
        yield ring((a, b, c, d, u, v))


def path_checks():
    # Right actions on flag labels. A string of n switches permutes n+1 flags.
    def reverse(first, length):
        return [j % 12 for end in range(first+length, first, -1)
                for j in range(first, end)]

    def perm(word):
        a = list(range(12))
        for k in word:
            u, v = k, (k+1) % 12
            a = [v if i == u else u if i == v else i for i in a]
        return a

    for start in range(12):
        end = (start + 6) % 12
        # Reverse all eight flags and restore the middle four.
        swap = lambda i: perm(reverse(i, 7) + reverse(i+2, 3))
        h = swap(start)
        assert h == swap(end)
        moved = {i for i in range(12) if h[i] != i}
        assert moved == {start, (start+1) % 12, end, (end+1) % 12}
        assert {h[start], h[(start+1) % 12]} == {end, (end+1) % 12}
        # The two six-node paths give the same endpoint swap.
        half = lambda i: perm([(i+k) % 12 for k in [0,1,2,3,4,5,4,3,2,1,0]])
        assert half(start) == half(end)
        assert half(start)[start] == end
    # Four alternating layers ending at the points. Undo each on a single node.
    for i in range(12):
        interval = {i}
        for color in (0, 1, 0, 1):
            new = {(j+d) % 12 for j in interval for d in (-1, 1)
                   if (j+d) % 2 == color} - interval
            interval |= new
        assert len(interval) == (9 if i % 2 else 7)
        assert all(interval - {(j+k) % 12 for k in range(7)} for j in range(0, 12, 2))
    counts = [sum((i+1) % 12 in q for i in q) for q in combinations(range(12), 8)]
    assert min(counts) == 4


def controls(rings, chosen):
    """Finite transvections, first binary, then weighted over F4."""
    # F4 = {0,1,w,1+w}, addition by xor, w^2 = 1+w.
    mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
    for weighted in (False, True):
        a = [[int(j in near[i]) for j in nodes] for i in nodes]
        if weighted:
            for i in set(nodes) - set(chosen):
                hits = sorted(near[i].intersection(chosen))
                assert len(hits) in (0, 2, 3)
                if len(hits) == 3:
                    for j, k in zip(hits, (1, 2, 3)):
                        a[i][j], a[j][i] = k, mul[k][k]
        delta = [int(i in chosen) for i in nodes]

        def act(v, i):
            t = 0
            for j in near[i]:
                t ^= mul[a[i][j]][v[j]]
            v[i] ^= t

        def identity(word):
            for j in nodes:
                v = [int(i == j) for i in nodes]
                for i in word:
                    act(v, i)
                v[j] ^= 1
                scalar = v[chosen[0]] if weighted else 0
                if any(x != mul[scalar][b] for x, b in zip(v, delta)):
                    return False
            return True

        if weighted:
            for i in nodes:
                v = delta.copy()
                act(v, i)
                assert v == delta
        for i, j in combinations(nodes, 2):
            assert not identity((i, j))
            assert identity((i, i))
            assert identity((i, j)*(3 if j in near[i] else 2))
        assert identity((25, 25))
        ok = [c for c in rings if identity(c[::-1]+c[1:-1])]
        if weighted:
            assert len(ok) == 1 and set(ok[0]) == set(chosen)
        else:
            assert not ok
        print("Weighted quotient" if weighted else "Binary model", "deflated rings:", len(ok))


if __name__ == "__main__":
    rings = list(matchings())
    keys = {frozenset(c) for c in rings}
    raw = [c for i in points for c in enumerate_paths((i,))]
    assert len(rings) == len(keys) == len(raw) == 468
    assert {frozenset(c) for c in raw} == keys
    assert Counter(frozenset(c) for c in frames()) == Counter({c: 12 for c in keys})
    for c in rings:
        rest = set(nodes) - set(c)
        invisible = {v for v in rest if near[v].isdisjoint(c)}
        assert len(invisible) == 4
        assert all(near[v] & invisible for v in rest)
    print("468 rings by two enumerations, 5,616 ordered frames, four nodes disjoint from each ring.")
    path_checks()
    print("Half swaps, frame exchanges and four layers verified.")
    controls(rings, rings[0])
