# SPDX-License-Identifier: Apache-2.0
"""The square contraction in BabySquare.md. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def spectrum():
    n, p = 4371, 96255
    v, h = F(9, 47), F(16, 47)
    c2 = 4620-16*155+7*38
    c3 = 900-16*F(57, 2)+7*5
    assert (c2, c3) == (2406, 479)
    adj, opp, met = 166-16*5, -116+16*F(7, 2), 52-16*F(3, 2)
    assert (adj, opp, met) == (86, -60, 28)

    # Scalar and primary blocks inside the primary tensor square.
    g0, g1 = c2-h, c3-2*h
    m0, m1 = p*h, c2-2*h
    l0 = (38-2*v)*837+153+v*v*n
    l1 = (38-2*v)*38+153
    assert l0 == 38*(837-v) and l1 == 25*m1/38
    assert g0**2 == 26*g0+(86-2*h)*m0+56+(28+h**2)*p+7*l0
    assert g1**2 == 26*g1+(86-2*h)*m1+56+7*l1

    skew = n*(n-1)//2
    assert p*(m0-g0)/2 == 153*skew
    assert all(t*t == 146*t+7*153 for t in (153, -7))
    sym = n*(n+1)//2-p-1
    residual = (m0-g0)*l0+p*(m1-g1)*l1-153**2*skew
    assert residual == 49*153*sym
    assert all(t*t == 26*t+56+7*153 for t in (49, -23))
    size = p*(p+1)//2-1-p-sym
    tr = p*(m0+g0)/2-g0-p*g1-49*sym
    r28 = (tr+2*size)/30
    neg2 = size-r28
    assert (sym, r28, neg2) == (9458750, 347643114, 4275362520)
    for g, l in ((49, 153), (28, 0), (-2, 0)):
        r = g+l
        assert r*r == 26*r+56+232*l
        assert g*r == 26*g+56+56*l

    def block(a, b, c):
        # b is the product of the off-diagonals.
        return a+c, a*c-b

    def fourth(t, d):
        return (t*t-2*d)**2-2*d*d

    r0 = block(n*v*v, p*(38*v)**2, l0+g0-m0)
    r1 = block(76*v, 50*v*m1, l1+g1-m1)
    assert r0 == (1597, -4866318) and r1 == (-330, -28044)
    value = fourth(*r0)+p*fourth(*r1)+sym*202**4+r28*28**4+neg2*(-2)**4
    assert value == 18534520173458241
    print("K4,4 =", value)

    # Combine terms of K2,3 in the order q^4, q²u, qw, u², h, H.
    # Derivative of tr(G³) along Gx, divided by six.
    ge = [0, 27, 12, 6, F(20, 3), 0]
    triple = [27, 18, F(20, 3), 0, 0, 0]
    direct = [0, 0, 27, 0, 12, 6]
    cross = [0, 0, 153, 0, 38, 0]
    coeff = [a+b+6*c-F(d, 3) for a, b, c, d in zip(direct, ge, triple, cross)]
    assert coeff == [162, 135, 28, 6, 6, 6]
    print("K2,3 coefficients", *coeff)


def edge(i, j):
    return (i, j) if i < j else (j, i)


def neighbors(n, graph):
    adj = [set() for _ in range(n)]
    for i, j in graph:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def label(n, graph):
    # Try every labelling that puts degrees in ascending order.
    adj = neighbors(n, graph)
    parts = [tuple(i for i in range(n) if len(adj[i]) == d) for d in range(5)]
    best = None
    for pieces in product(*(permutations(part) for part in parts)):
        order = {v: i for i, v in enumerate(sum(pieces, ()))}
        test = tuple(sorted(edge(order[i], order[j]) for i, j in graph))
        if best is None or test < best:
            best = test
    return best


def candidate(n, graph):
    # Return None for diagrams already reducible by local rules.
    if len(graph) != len(set(graph)) or any(i == j for i, j in graph):
        return None
    adj = neighbors(n, graph)
    if any(len(adj[i] & adj[j]) >= 2 for i, j in graph):
        return None
    return label(n, graph)


def check(n, free):
    m = 2*n-free//2
    diagrams = set()
    for graph in combinations(combinations(range(n), 2), m):
        degrees = list(map(len, neighbors(n, graph)))
        if max(degrees) > 4 or sorted(degrees) != degrees:
            continue
        key = candidate(n, graph)
        if key is not None:
            diagrams.add(key)

    # Row reduction of the three-pairing identity, modulo smaller graphs.
    pivots = {}
    for graph in sorted(diagrams):
        adj = neighbors(n, graph)
        for j, k in graph:
            for i in adj[j] & adj[k]:
                # Hold the two slots of i fixed. -1 denotes a free slot.
                left = list(adj[j]-{i, k})+[-1]*(4-len(adj[j]))
                right = list(adj[k]-{i, j})+[-1]*(4-len(adj[k]))
                assert len(left) == len(right) == 2
                base = set(graph)
                for a, ends in ((j, left), (k, right)):
                    for b in ends:
                        if b >= 0:
                            base.remove(edge(a, b))
                row = {graph: F(1)}
                for z in (0, 1):
                    wires = [(j, left[0]), (j, right[z]), (k, left[1]), (k, right[1-z])]
                    new = list(base)+[edge(a, b) for a, b in wires if b >= 0]
                    t = candidate(n, new)
                    if t is not None:
                        assert t in diagrams
                        row[t] = row.get(t, 0)+1
                while row:
                    col = max(row)
                    lead = row[col]
                    if col not in pivots:
                        pivots[col] = {k: F(x, lead) for k, x in row.items()}
                        break
                    for key, coeff in pivots[col].items():
                        row[key] = row.get(key, 0)-lead*coeff
                        if not row[key]:
                            del row[key]
    left = diagrams-set(pivots)
    print(n, "vertices,", free, "free slots,", len(diagrams), "before,", len(left), "after")
    return left


def bipartite(a, b, missing=False):
    return label(a+b, [(i, j) for i in range(a) for j in range(a, a+b)
                       if not (missing and i == 0 and j == a)])


if __name__ == "__main__":
    spectrum()
    for n in (5, 6):
        for free in (8, 6, 4, 2, 0):
            expected = {(5, 8): {bipartite(2, 3)},
                        (6, 8): {bipartite(2, 4), bipartite(3, 3, True)},
                        (6, 6): {bipartite(3, 3)}}
            assert check(n, free) == expected.get((n, free), set())
