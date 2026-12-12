# SPDX-License-Identifier: Apache-2.0
"""Exact obstruction to a four-vertex moment formula in BabyLift.md."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial

from baby_moments import n, N, lam, mu, a, b

# Each vertex is the quartic U. Edges are contractions, with the unused
# slots all set to x. Pad to degree eight by factors of q = (x,x).
shape = ((0, ()), (1, ()), (2, ((0, 1),)), (2, ()),
         (3, ((0, 1), (1, 2))), (4, ((0, 1), (1, 2), (2, 3), (0, 3))))
target = [N*z for z in (1, lam, lam**2, lam**2, lam**3, lam**4+1938*mu**4)]


def polynomial(v):
    x, y = v
    return [153*y, x+38*y]


def diamond():
    # Compare the two sides on the columns W and J.
    for u in ([1, 0], [0, 1]):
        p = polynomial(u)
        q = polynomial(p)
        r = polynomial(q)
        val = [r[i]+14*q[i]-101*p[i]-114*u[i] for i in range(2)]
        w, j = F(47, 9)*u[0]+u[1], u[0]+837*u[1]
        assert val == [1431*w+369*j, 369*w+101*j]


def is_k44(size, edges):
    if size != 8 or len(set(edges)) != 16:
        return False
    right = {j for i, j in edges if i == 0}
    return len(right) == 4 and all((i in right) != (j in right) for i, j in edges)


def solve(matrix, targets):
    rows = [list(map(F, row))+[F(v)] for row, v in zip(matrix, targets)]
    for j in range(len(rows)):
        i = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[i] = rows[i], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x-row[j]*v for x, v in zip(row, rows[j])]
    return [row[-1] for row in rows]


def pair(a, b):
    return (a, b) if a <= b else (b, a)


def sort(ee):
    return tuple(sorted((pair(a, b) for (a, b) in ee)))


# Remove chosen vertices, retaining the dangling wires with negative labels.
def cut(n, g, parts, wires):
    edges = list(g)
    keep = dict()
    for i in range(n):
        if i not in parts:
            keep[i] = len(keep)
    ports = []
    for (a, b) in wires:
        edges.remove(pair(a, b))
    new = []
    for (a, b) in edges:
        if a in parts:
            i = -len(ports) - 1
            ports.append(a)
        else:
            i = keep[a]
        if b in parts:
            j = -len(ports) - 1
            ports.append(b)
        else:
            j = keep[b]
        new.append(pair(i, j))
    idx = sorted(range(len(ports)), key=lambda i: parts.index(ports[i]))
    return (len(keep), new, [-i - 1 for i in idx])


# Glue each replacement to those wires, then erase metric edges.
def contract(left, edges, terms):
    ans = Counter()
    for (coef, w) in terms:
        pairs = list(edges)
        k = left
        for q in w:
            if len(q) == 4:
                pairs += [(i, k) for i in q]
                k += 1
            else:
                pairs.append(tuple(q))
        while True:
            v = min((min(e) for e in pairs)) if pairs else 0
            if v >= 0:
                break
            ids = [i for (i, e) in enumerate(pairs) if v in e]
            assert len(ids) in (1, 2)
            if len(ids) == 1:
                assert pairs.pop(ids[0]) == (v, v)
                coef *= n
            else:
                (j, i) = ids
                pairs.append((sum(pairs.pop(i)) - v, sum(pairs.pop(j)) - v))
        for (t, d) in ev(k, sort(pairs)).items():
            ans[t] += coef * d
    return ans


# A contraction is a linear combination of a scalar and unresolved graphs.
@lru_cache(None)
def ev(n, g):
    if n == 0:
        return Counter({(): 1})
    assert len(g) == 2 * n
    for ((i, j), m) in Counter(g).items():
        if i == j:
            (k, e, t) = cut(n, g, (i,), [(i, i)])
            return contract(k, e, [(837, [t])])
        if m >= 2:
            (k, e, t) = cut(n, g, (i, j), [(i, j), (i, j)])
            return contract(k, e, [(38, [t]), (153, [t[:2], t[2:]])])
    adj = [set() for _ in range(n)]
    for (i, j) in g:
        adj[i].add(j)
        adj[j].add(i)
    for (i, j) in g:
        ne = adj[i] & adj[j]
        if len(ne) >= 2:
            (a, b) = sorted(ne)[:2]
            (k, e, t) = cut(n, g, (a, b, i, j), [(i, j), (i, a), (i, b), (j, a), (j, b)])
            (x, y, u, v) = (t[:2], t[2:4], t[4], t[5])
            # Extra labels -10, -11, -12 denote new internal wires.
            return contract(k, e, [
                (101, [x + [u, -10], y + [v, -10]]),
                (101, [x + [v, -10], y + [u, -10]]),
                (-14, [x + [-10, -11], y + [-10, -12], [u, v, -11, -12]]),
                (114, [x + y, [u, v]]), (369, [x, y + [u, v]]),
                (369, [y, x + [u, v]]), (1431, [x, y, [u, v]])])
    return Counter({(n, g): 1})


def diagram(i, u, d):
    (size, internal) = shape[i]
    fixed = tuple(((a + u, b + u) for (a, b) in internal))
    slots = [x for x in range(u, u + size) for _ in range(4)]
    for (a, b) in fixed:
        slots.remove(a)
        slots.remove(b)
    for j in range((8 - len(slots)) // 2):
        slots.extend([d + j] * 2)
    assert len(slots) == 8
    return (size, fixed, slots)


def delta_reduce(edges, k):
    edges = list(edges)
    loops = 0
    while edges and max((b for (a, b) in edges)) >= k:
        j = max((b for (a, b) in edges))
        i = next((i for (i, e) in enumerate(edges) if e[1] == j))
        (a, _) = edges.pop(i)
        if a == j:
            loops += 1
        else:
            i = next((i for (i, e) in enumerate(edges) if e[1] == j))
            (b, _) = edges.pop(i)
            edges.append(pair(a, b))
    return (loops, tuple(sorted(edges)))


# Combine equal slots before iterating over all 8! pairings.
def gram_counts(i, j):
    """Map (nU,sorted-edge-tuple) to the integer multiplicity including closed delta factors."""
    k = shape[i][0] + shape[j][0]
    (a, g, x) = diagram(i, 0, k)
    (b, h, y) = diagram(j, a, k + 4)
    c = Counter(y)
    out = Counter()

    def rec(i, edges, mult):
        if i == 8:
            (loops, ee) = delta_reduce(edges, k)
            out[k, ee] += mult * n ** loops
            return mult
        count = 0
        for (t, u) in c.items():
            if u <= 0:
                continue
            c[t] -= 1
            count += rec(i + 1, edges + (pair(x[i], t),), mult * u)
            c[t] += 1
        return count
    assert rec(0, g + h, 1) == factorial(8)
    return out


def main():
    diamond()
    u, v = F(1, 49), F(1, 784)
    k = (a+b*lam-1-v*(F(N, n)-1))/(u*u-v*u)
    l = (F(N, n)-1-k*u)/v
    norm = N*(1+k*u**4+l*v**4)
    assert norm == F(2705813524440000, 117649)
    gram = [[F(0)]*6 for i in range(6)]
    extra = F(0)
    for i, j in combinations_with_replacement(range(6), 2):
        val = F(0)
        for (size, g), mult in gram_counts(i, j).items():
            for key, coeff in ev(size, sort(g)).items():
                if key:
                    assert i == j == 5 and is_k44(*key)
                    extra += coeff*mult
                else:
                    val += coeff*mult
        gram[i][j] = gram[j][i] = val/factorial(8)
    assert extra/factorial(8) == F(4, 315)
    assert gram[5][5] == F(1001696853393984879, 35)
    ans = solve(gram[:5]+[target], target[:5]+[norm])
    forced = (target[5]-sum(gram[5][i]*ans[i] for i in range(6)))/ans[5]*F(315, 4)
    assert forced == F(-1989770695637701305573, 13147) < 0
    print("First five rows and squared norm force", *ans)
    print("Required value of the nonnegative K4,4 contraction", forced)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
