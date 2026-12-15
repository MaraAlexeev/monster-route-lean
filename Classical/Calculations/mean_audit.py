# SPDX-License-Identifier: Apache-2.0
"""Independent contraction review of MeanClosure. Standard library, unscaled F.
Every tuple of length three is a primary cubic, every pair is a delta.
Parallel edges and loops are allowed. All summed indices occur twice.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from functools import lru_cache

n, A = 196883, Q(13858, 3)
calls = Counter()


def trace4(a, b, c, d):
    for x, y, z, w, m, p in (
        (a, b, c, d, Q(965, 9), Q(496, 3)),
        (a, d, b, c, Q(965, 9), Q(496, 3)),
        (a, c, b, d, Q(40, 3), -116),
    ):
        yield m, [(x, y), (z, w)]
        yield p, [(x, y, -1), (-1, z, w)]


def trace5(arms):
    # Share only the nonalternating part. Used in pairs with one transposition.
    for i in range(5):
        a, b, c, d, e = arms[i:] + arms[:i]
        yield Q(185, 9), [(a, b), (c, d, e)]
        yield Q(10, 3), [(a, c), (b, d, e)]
        for p, q, r, s, t in ((a,b,d,e,Q(89,3)), (a,d,b,e,4), (a,e,b,d,-22)):
            yield t, [(p,q,-1), (-1,c,-2), (-2,r,s)]


def value(factors):
    # Eliminate deltas before reading the trivalent multigraph.
    d = [v for v in factors if len(v) == 2]
    f = [v for v in factors if len(v) == 3]
    assert len(f) + len(d) == len(factors)
    circles = 0
    while d:
        a, b = d.pop()
        if a == b:
            circles += 1
        else:
            d = [tuple(a if x == b else x for x in v) for v in d]
            f = [tuple(a if x == b else x for x in v) for v in f]
    # Consecutive nonnegative integers, freed negative labels for trace rules.
    names = {}
    verts = tuple(tuple(names.setdefault(x, len(names)) for x in v) for v in f)
    return n**circles * evaluate(verts)


@lru_cache(None)
def evaluate(f):
    if not f:
        return Q(1)
    assert len(f) <= 12
    assert set(Counter(x for t in f for x in t).values()) == {2}
    if any(len(set(t)) < 3 for t in f):
        calls[1] += 1
        return 0
    # The first two cases need no cycle search.
    adj = [{} for t in f]
    owner = {}
    for i, t in enumerate(f):
        for x in t:
            if x not in owner:
                owner[x] = i
                continue
            j = owner[x]
            if j in adj[i]:
                calls[2] += 1
                remaining = [v for k,v in enumerate(f) if k not in (i,j)]
                pair = tuple(u for k in (i,j) for u in f[k] if u not in (x,adj[i][j]))
                return A * value(remaining + [pair])
            adj[i][j] = adj[j][i] = x
    # A triangle-free simple 3-regular graph of order <= 12 has a square
    # or pentagon. Breadth-first search enumerates the shortest cycles.
    paths = [[i] for i in range(len(f))]
    while paths:
        nxt = []
        cycle = None
        for p in paths:
            if len(p) >= 3 and p[0] in adj[p[-1]]:
                cycle = p
                break
            nxt += [p + [i] for i in adj[p[-1]] if i not in p]
        if cycle:
            break
        paths = nxt
    size = len(cycle)
    assert size in (3,4,5)
    calls[size] += 1
    edges = [adj[v][cycle[i-1]] for i,v in enumerate(cycle)]
    arms = [next(x for x in f[v] if x not in edges) for v in cycle]
    rest = [v for i,v in enumerate(f) if i not in cycle]
    if size == 3:
        return 899 * value(rest + [tuple(arms)])
    if size == 4:
        return sum(k * value(rest + g) for k,g in trace4(*arms))
    # Five distinct off-cycle neighbors have ten free stubs. At most two
    # other vertices outside these ten vertices can receive only six.
    ext = [next(i for i in adj[v] if i not in cycle) for v in cycle]
    assert len(set(ext)) == 5
    i = next(i for i in range(5) if ext[i] in adj[ext[i-2]])
    swap = arms.copy()
    swap[i], swap[i-1] = swap[i-1], swap[i]
    # The swapped graph now has a square. The alternating terms cancel.
    lower = sum(k * value(rest + g) for slots in (arms,swap) for k,g in trace5(slots))
    swapped = [(edges[j],edges[(j+1)%5],swap[j]) for j in range(5)]
    return lower - value(rest + swapped)


def tensor(kind, prime=False):
    # The indicated symmetric expression, output indices p q, skew input
    # c d, two x slots labeled x y. Expand both multiplication orders.
    for i,j in (('p','q'),('q','p')):
        def net(k,*slots):
            return k, [tuple(v.upper() if prime else v for v in s)
                       for s in slots]
        if kind == 0:
            yield net(1, 'xye', i+'ec','d'+j)
        elif kind == 1:
            yield net(1, i+'xe','eyc','d'+j)
        elif kind == 2:
            # On the skew anticommutator, Pi = (K + I/3)/282.
            yield net(Q(1, 846), i+'xe','eyc','d'+j)
            yield net(Q(1, 846), i+'xc','dy'+j)
            yield net(Q(1, 282), i+'xe','eab','byc','da'+j)
            yield net(Q(1, 282), i+'xe','eac','dyb','ba'+j)
        elif kind == 3:
            yield net(Q(1, 2),i+'x',j+'c','dy')


def symmetric():
    # 54 Pi_G on a symmetric pair. Use the polynomial in K directly.
    yield Q(7,3), ['pP','qQ']
    yield 1, ['pPk','qQk']
    yield -(A+Q(7,3))/n, ['pq','PQ']
    yield -(899+Q(7,3))/A, ['pqk','PQk']


def alternating():
    for k,a,b in ((1,'C','D'),(-1,'D','C')):
        yield Q(k, 1692), ['c'+a,'d'+b]
        yield Q(k, 564), ['c'+a+'l','d'+b+'l']


def entry(i, j):
    total = Q(0)
    pairings = (['xX','yY'],['xY','yX'],['xy','XY'])
    for (a,f), (b,g), (h,H), (z,Z), p in product(
        tensor(i), tensor(j,True), symmetric(), alternating(), pairings
    ):
        total += Q(a*b*h*z,54) * value(f+g+H+Z+p)
    return total


def main():
    assert __debug__
    gram = [[entry(i,j) for j in range(4)] for i in range(4)]
    for row in gram:
        print(*row)
        assert sum(a*b for a,b in zip(row,(13,-78,47,-572))) == 0
    assert gram == [list(row) for row in zip(*gram)]
    print('Reduction counts', dict(calls))


if __name__ == '__main__':
    main()
