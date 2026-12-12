# SPDX-License-Identifier: Apache-2.0
"""An integer check of the fifth-trace implication using only cycles through four.

Run with python3 -B fifth_from_ranks.py. No table or external package is needed.
"""
from itertools import permutations
import independent_hexagon as ih


def canonical_tree(edges):
    """Forget names of internal vertices, keeping all external labels fixed."""
    vertices = sorted({v for edge in edges for v in edge if v >= 0})
    def rename(order):
        labels = dict(zip(vertices, order))
        return tuple(sorted(tuple(sorted(labels.get(v, v) for v in edge))
                            for edge in edges))
    return min(rename(p) for p in permutations(vertices))


def pair(left, right):
    total = 0
    for g, c in left:
        for h, e in right:
            # The five external labels are -1,...,-5. Identify the two
            # lists of leaves, keeping internal vertices disjoint.
            def top(v):
                return 20-v if v < 0 else v

            def bottom(v):
                return 20-v if v < 0 else 10+v

            total += c*e*ih.close([(top(i), top(j)) for i, j in g] +
                                  [(bottom(i), bottom(j)) for i, j in h])
    return total


def verify():
    ih.closed_cubic.cache_clear()
    fifth = ih.rules.pop(5)
    try:
        polynomial = short_contractions()
    finally:
        ih.rules[5] = fifth
    # Only after proving the identity, compare with the rule used downstream.
    assert len(polynomial) == 25
    assert {canonical_tree(g): c for g, c in polynomial} == fifth
    print('All 25 terms match the downstream rule')


def short_contractions():
    # Supply the proposed degree-five terms explicitly, and prohibit use
    # of the degree-five replacement in the closed-graph calculation.
    assert set(ih.rules) == {2, 3, 4}
    assert ih.D == 196883
    pentagons = []
    trees = []
    for p in [(-1, -2, -3, -4, -5), (-2, -1, -3, -4, -5)]:
        pentagons.append((ih.cycle(list(range(5))) + list(enumerate(p)), 1))
        a, b, c, d, e = p
        for _ in range(5):
            for coeff, u, v, w in [(89, b, d, e), (12, d, b, e), (-66, e, b, d)]:
                trees.append(([(a, 0), (u, 0), (0, 1), (c, 1),
                               (1, 2), (v, 2), (w, 2)], coeff))
            trees.append(([(a, b), (c, 0), (d, 0), (e, 0)], 185))
            trees.append(([(a, c), (b, 0), (d, 0), (e, 0)], 30))
            a, b, c, d, e = b, c, d, e, a

    # The two joined pentagons always share an adjacency, hence a square.
    a = pair(pentagons, pentagons)
    b = pair(pentagons, trees)
    c = pair(trees, trees)
    assert a == b == c == 60315403447894794439968
    print('Three inner products', a, b, c)
    print('Squared error', a-2*b+c)

    # A single pentagon has a nonzero orthogonal alternating remainder.
    x, y = pentagons[:1], trees[:25]
    h = pair(x, x)-2*pair(x, y)+pair(y, y)
    assert h == 8725440032651864545920
    assert not ih.pentagons
    print('Squared alternating norm', h)
    print('Degree-five replacements used', sum(ih.pentagons.values()))
    return y


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
