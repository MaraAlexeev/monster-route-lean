# SPDX-License-Identifier: Apache-2.0
"""Verification of TenSlots.md and SixIndices.md, using CTblLib as in LocalSupport.md."""
from functools import lru_cache
from itertools import permutations, product
from math import gcd

from independent_hexagon import sextic, fold, close
from local_support import average, row_of_degree, powers, chars, L, P


def character_checks():
    small, large = map(row_of_degree, (21296876, 19360062527))
    assert all(p*p - P[i] == 2*(u+v)
               for p, i, u, v in zip(P, powers[2], small, large))
    last = chars[L]
    assert [average(last, *([P]*j)) for j in range(6)] == [0, 0, 0, 0, 0, 1]
    assert [average(last, last, x) for x in (small, large)] == [0, 1]
    assert 845*small[0] - large[0] == -6929*P[0]
    assert average(P, P, P, P) == 6
    print("Multiplicity checks on the last layer passed")

    for t, expected in enumerate((59, 41)):
        pair = [p*p - t*u for p, u in zip(P, small)]
        flip = [P[i] + t*u for i, u in zip(powers[2], small)]
        total = (average(pair, pair, pair)
                 + 2*average([pair[i] for i in powers[3]])
                 + 3*average(flip, [pair[i] for i in powers[2]]))
        assert total == 6*expected
        print("Invariant dimension, small skew removed" if t else "Invariant dimension",
              expected)


# External legs -1,...,-6. All other indices denote internal vertices.
# The trivalent vertex is the primary cubic scaled by sqrt(3).
group = [tuple((x+2*i) % 6 for x in range(6)) for i in range(3)]
group += [tuple((1-x+2*i) % 6 for x in range(6)) for i in range(3)]


def rename(graph, labels):
    return tuple(tuple(labels[-x-1] if x < 0 else x for x in edge) for edge in graph)


def permute(graph, p):
    return rename(graph, [-x-1 for x in p])


def four(t, i, j, k, l, a, b):
    """The three metric pairings and the three cubic pairings."""
    v = [j, k, l][t % 3]
    y, z = [w for w in (j, k, l) if w != v]
    if t < 3:
        return [(i, v), (y, z)]
    return [(a, b), (i, a), (v, a), (y, b), (z, b)]


def triangle(choices):
    edges = []
    for i, choice in enumerate(choices):
        edges += four(choice, -2*i-1, -2*i-2, 6+i, 6+(i+1) % 3, 2*i, 2*i+1)
    # Only the span matters, so a nonzero scalar can be discarded.
    return fold(edges)[1]


def ordered(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))


@lru_cache(None)
def canonical(graph):
    # A deterministic relabeling for caching. It need not merge all isomorphisms.
    graph = ordered(graph)
    labels = {}
    for q in range(1, 7):
        for edge in graph:
            if -q in edge:
                v = sum(edge)+q
                if v >= 0 and v not in labels:
                    labels[v] = len(labels)
    while True:
        extras = sorted((labels[i], j) for edge in graph for i, j in (edge, edge[::-1])
                        if i in labels and j >= 0 and j not in labels)
        if not extras:
            break
        labels[extras[0][1]] = len(labels)
    return ordered((labels.get(i, i), labels.get(j, j)) for i, j in graph)


def sym(graph):
    return min(canonical(permute(graph, p)) for p in group)


def forbidden(graph):
    """Apply (3K+I)(I-flip) to slots b,c before the group average."""
    flip = [0, 2, 1, 3, 4, 5]
    labels = [-1, 11, 12, -4, -5, -6]
    terms = []
    for sign, v in [(1, graph), (-1, permute(graph, flip))]:
        scalar, image = fold(list(rename(v, labels)) + [(11, -2), (12, -3), (11, 12)])
        terms += [(sign*scalar, sym(image)), (sign, sym(v))]
    return terms


@lru_cache(None)
def inner(d, e):
    """Six times the inner product after both group averages."""
    if not d or not e:
        return 0
    left = [(a+15 if a < 0 else a+17, b+15 if b < 0 else b+17) for a, b in d]
    return sum(close(left + [(a+27 if a >= 0 else 14-p[-a-1],
                              b+27 if b >= 0 else 14-p[-b-1]) for a, b in e])
               for p in group)


def dot(x, y):
    return sum(i*j*inner(d, e) for i, d in x for j, e in y)


def rank(matrix):
    basis = {}
    for original in matrix:
        row = original[:]
        for j, w in basis.items():
            if row[j] == 0:
                continue
            row = [w[j]*a-row[j]*b for a, b in zip(row, w)]
            d = 0
            for value in row:
                d = gcd(d, value)
            if d > 1:
                row = [v//d for v in row]
        if any(row):
            pivot = next(j for j, v in enumerate(row) if v)
            basis[pivot] = row
    return len(basis)


def witnesses():
    # Character theory gives an upper bound of 18. Select 18 candidates
    # with modular arithmetic. All ranks are then checked over the integers.
    forests = sorted({canonical(permute(d, p)) for d in sextic[:-1]
                      for p in permutations(range(6))})
    prime = 1000000007
    chosen, inverse = [], []
    for graph in forests:
        v = forbidden(graph)
        b = [dot(v, w) % prime for w in chosen]
        c = [sum(i*j for i, j in zip(b, w)) % prime for w in inverse]
        delta = (dot(v, v) - sum(i*j for i, j in zip(b, c))) % prime
        if not delta:
            continue
        t = pow(delta, -1, prime)
        inverse = [[(w+i*j*t) % prime for w, j in zip(row, c)] + [-i*t % prime]
                   for row, i in zip(inverse, c)] + [[-j*t % prime for j in c] + [t]]
        chosen.append(v)
        if len(chosen) == 18:
            return chosen
    raise AssertionError("Insufficient witnesses")


def check():
    character_checks()
    assert rank([[close(four(i, 0, 1, 2, 3, 4, 5) + four(j, 0, 1, 2, 3, 6, 7))
                  for j in range(6)] for i in range(6)]) == 6
    triangles = sorted({sym(triangle(t)) for t in product(range(6), repeat=3)})
    mixed = sym(permute(sextic[2], (0, 2, 5, 1, 3, 4)))
    extra = sym(permute(sextic[4], (1, 2, 3, 4, 5, 0)))
    rows = witnesses() + [[(1, d)] for d in triangles if d] + [[(1, mixed)], [(1, extra)]]
    matrix = [[dot(x, y) for y in rows] for x in rows]
    assert matrix == [list(r) for r in zip(*matrix)]
    m = len(rows)
    runs = [(0, 18), (18, m-2), (0, m-2), (0, m-1), (0, m)]
    ranks = [rank([row[a:b] for row in matrix[a:b]]) for a, b in runs]
    print("Exact ranks", ranks)
    assert ranks == [18, 40, 51, 52, 53]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
