# SPDX-License-Identifier: Apache-2.0
"""Check four symmetric-cubic identities by exact closed graph reductions.

Run with Python 3.9 or later. Uses only the standard library and integers.

Assume a symmetric trilinear form T on C^783. Define
    K(X)[i,j] = sum(conj(T[a,i,l]) T[a,j,k] X[k,l] over a,k,l).
The only reductions used are K(I) = 98 I and K^2 = 10 K + 11 Id + 11 tr(.) I.
No coordinates for T, known root system, or group facts enter the check.

The expressions below use both ordered indices of each symmetric pair.
The identity on symmetric tensors is the projector (Id + swap) / 2.
We scale L by 120 and U by 1/3 so every coefficient is integral.
We compute the full squared Hilbert-Schmidt norm of each residual.

An edge joins T to its complex conjugate. Delta tensors join opposite
signs and become wires. A standalone wire circle contributes 783.
Closed graphs have at most 12 trivalent vertices, so a double edge or
square always exists. Indeed a simple cubic bipartite graph with no
square has at least 1 + 3*2 = 7 vertices in each part.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations

N = 783


# A term is (integer weight, T vertices, conjugate T vertices, delta wires).
# Lowercase labels are tensor slots. Every internal slot occurs twice.
def Y2(i, j, k, a, b):
    """Twice Y_i[jk,ab], symmetrizing the domain pair."""
    u, v = "u", "v"
    return [
        (1, (u+j+a, v+k+b), (i+u+v,), ()),
        (1, (u+j+b, v+k+a), (i+u+v,), ()),
        (1, (b+j+k,), (), (i+a,)),
        (1, (a+j+k,), (), (i+b,)),
    ]


def BM(i, j, k, a, b):
    """(B_i M)[jk,ab]."""
    u, v = "u", "v"
    return [
        (1, (k+a+b,), (), (i+j,)),
        (1, (j+a+b,), (), (i+k,)),
        (1, (u+j+k, v+a+b), (i+u+v,), ()),
    ]


def scaled(terms, factor):
    return [(factor*w, t, bar, delta) for w, t, bar, delta in terms]


def L120(i, j, k, a, b):
    """120 L_i = 10 Y_i - B_i M."""
    return scaled(Y2(i, j, k, a, b), 5) + scaled(BM(i, j, k, a, b), -1)


def Uthird(i, j, k, a, b):
    """U_i / 3 = 2 Y_i + B_i M."""
    return Y2(i, j, k, a, b) + BM(i, j, k, a, b)


def conjugate(terms):
    return [(w, bar, t, delta) for w, t, bar, delta in terms]


def multiply(left, right):
    """Einstein product. Rename the internal indices of the right factor."""
    def fresh(nodes):
        return tuple(s.replace('u', 'x').replace('v', 'y') for s in nodes)

    return [
        (p*q, t+fresh(a), bar+fresh(b), delta+fresh(d))
        for p, t, bar, delta in left for q, a, b, d in right
    ]


def H(j, k, a, b):
    """H = 72 Pi + 36 M^dagger M."""
    return [
        (36, (), (), (j+a, k+b)),
        (36, (), (), (j+b, k+a)),
        (36, ("u"+a+b,), ("u"+j+k,), ()),
    ]


def mixed(i, j, a, b, c, d):
    """(U_i L_j^dagger)[ab,cd] multiplied by 40."""
    return multiply(Uthird(i, a, b, 'e', 'f'),
                    conjugate(L120(j, c, d, 'e', 'f')))


def tests():
    ident = [(1, (), (), ('ac', 'bd')), (1, (), (), ('ad', 'bc'))]
    product = multiply(conjugate(L120(*'iabef')), L120(*'iefcd'))
    yield 'sum conj(L_i) L_i = 9 Pi', 'abcd', (
        product + scaled(ident, -9 * 120**2 // 2))

    # Adjacent transpositions generate all permutations on four letters.
    for order in ('bacd', 'acbd', 'abdc'):
        yield 'U_i symmetric under ' + order, 'iabcd', (
            Uthird(*'iabcd') + scaled(Uthird('i', *order), -1))

    yield 'L_i H = U_i', 'iabcd', (
        multiply(L120(*'iabef'), H(*'efcd'))
        + scaled(Uthird(*'iabcd'), -360))

    # Swapping j with each member of ab generates the permutations of jab.
    for order in ('ajb', 'baj'):
        yield 'U_i L_j^dagger symmetric under ' + order, 'ijabcd', (
            mixed(*'ijabcd') + scaled(mixed(*('i'+order+'cd')), -1))


def validate(term, free):
    """Check index counts. The graph builder checks the edge colors."""
    _, t, bar, delta = term
    assert all(len(s) == 3 for s in t+bar)
    assert all(len(s) == 2 for s in delta)
    occurrences = Counter("".join(t+bar+delta))
    assert set(free) == {s for s, n in occurrences.items() if n == 1}
    assert all(n == (1 if s in free else 2) for s, n in occurrences.items())


def graph(left, right, free):
    """Contract left against conjugate(right), returning circles and adjacency."""
    # Uppercase the private indices of the second term to keep them disjoint.
    def rename(nodes):
        return tuple(''.join(c if c in free else c.upper() for c in node)
                     for node in nodes)

    _, t, bar, delta = left
    _, a, b, d = right
    t, bar, delta = t+rename(b), bar+rename(a), delta+rename(d)
    assert len(t) == len(bar) <= 6

    # Joining two ends of the same wire closes a free circle.
    parent = {}

    def find(c):
        while c in parent:
            c = parent[c]
        return c

    circles = 0
    for p, q in delta:
        p, q = find(p), find(q)
        if p == q:
            circles += 1
        else:
            parent[p] = q

    white = {find(c): i for i, node in enumerate(t) for c in node}
    black = {find(c): i for i, node in enumerate(bar) for c in node}
    assert white.keys() == black.keys() and len(white) == 3*len(t)
    edges = [[0]*len(t) for _ in t]
    for c, i in white.items():
        edges[i][black[c]] += 1
    return circles, tuple(map(tuple, edges))


@lru_cache(maxsize=None)
def reduce_graph(edges):
    """Evaluate a 3-regular bipartite multigraph by double edges and squares."""
    n = len(edges)
    if not n:
        return 1
    assert all(sum(row) == 3 for row in edges)
    assert all(sum(col) == 3 for col in zip(*edges))

    # A double edge uses the 98 contraction. A triple closes a circle too.
    for i, row in enumerate(edges):
        for j, count in enumerate(row):
            if count < 2:
                continue
            rows = [r for r in range(n) if r != i]
            cols = [c for c in range(n) if c != j]
            bypass = tuple(tuple(edges[r][c] + edges[r][j]*edges[i][c]
                                 for c in cols) for r in rows)
            return 98 * (N if count == 3 else 1) * reduce_graph(bypass)

    for i, k in combinations(range(n), 2):
        common = [c for c in range(n) if edges[i][c] and edges[k][c]]
        if len(common) < 2:
            continue
        j, l = common[:2]
        rows = [r for r in range(n) if r not in (i, k)]
        cols = [c for c in range(n) if c not in (j, l)]

        # Four exterior ends, one per deleted vertex. Coincidences allowed.
        u, v = (next(c for c in cols if edges[r][c]) for r in (i, k))
        a, b = (next(r for r in rows if edges[r][c]) for c in (j, l))

        # The 10 K term keeps one new vertex of each color, joined together.
        bridge = tuple(tuple(edges[r][c] for c in cols)
                       + ((r == a) + (r == b),) for r in rows)
        bridge += (tuple((c == u) + (c == v) for c in cols) + (1,),)

        # The two delta terms join the exterior ends in the two possible ways.
        def join(x, y):
            return tuple(tuple(edges[r][c]
                               + int(r == a and c == x)
                               + int(r == b and c == y)
                               for c in cols) for r in rows)

        return (10*reduce_graph(bridge)
                + 11*reduce_graph(join(u, v))
                + 11*reduce_graph(join(v, u)))

    raise AssertionError("No double edge or square in a nonempty graph")


def norm_terms(terms, free):
    """Full expansion, including both orders of every cross term."""
    for term in terms:
        validate(term, free)
    weights = Counter()
    for left in terms:
        for right in terms:
            circles, edges = graph(left, right, free)
            weights[edges] += left[0]*right[0]*N**circles
    return sum(weight * reduce_graph(edges) for edges, weight in weights.items())


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for name, free, residual in tests():
        norm = norm_terms(residual, free)
        print(f"{name}    {len(residual)**2} terms    scaled squared norm = {norm}")
        assert norm == 0
        # Negative control. Flipping only the first term must leave
        # minus twice that term, so its squared norm should quadruple.
        first = norm_terms(residual[:1], free)
        changed = scaled(residual[:1], -1) + residual[1:]
        assert first > 0 and norm_terms(changed, free) == 4 * first
    print("All seven sign-flip controls gave positive residuals.")


if __name__ == "__main__":
    main()
