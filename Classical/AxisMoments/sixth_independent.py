# SPDX-License-Identifier: Apache-2.0
"""Standalone verification of FifthFromRanks.md and SixthFromRanks.md.

Run python3 -B sixth_independent.py with assertions enabled.
Only Python's standard library is needed. The input hypotheses are the scaled
short trace identities from RankIdentity.md. All moment coefficients below
are candidate values, and their consequences are tested from those traces.
No project source, precomputed graph values or character tables are imported.

The shortest reductions use direct tensor identities for cycles through four.
The fifth-rule check uses no pentagon reduction. Beyond that, direct swaps
or two-step swaps suffice for all encountered graphs with girth five.
At girth six only the 14-vertex Heawood graph can appear. Grow two disjoint
binary trees to depth two from the ends of one edge. Their 14 vertices
exhaust the graph. The four leaves per side must be joined across in a
single 8-cycle. Each sibling pair has to be opposite on this cycle to
avoid a 4-cycle. This determines the graph up to isomorphism. Its value
is checked by substituting zero, one and the candidate in a two-pentagon
overlap. The coefficient is nonzero.

In the triple calculation, use symmetrization before a fixed K_12 in place
of an average of three positions. Trace subtraction for M6 uses the rank-one
column predictions directly. The fusion calculation uses separate graph
contractions of UU, UV and VV, including all E endpoints in UV and all
off-diagonal terms of VV, without substituting ME = 32 E. A separate
norm-square calculation checks every lower norm and multiplication
constraint directly on the proposed tensors.
"""
if not __debug__:
    raise RuntimeError('Enable assertions')
from itertools import product, combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial
DIM = 196883

class Eval:

    def __init__(self):
        self.count = Counter()
        self.heawood = 0

    def run(self, g):
        # metric collapse by connected components of degree-2 vertices
        G = defaultdict(list)
        for (a, b) in g:
            G[a].append(b)
            G[b].append(a)
        trivalent = {v: i for (i, v) in enumerate(sorted((v for v in G if len(G[v]) == 3)))}
        metrics = {v for v in G if len(G[v]) == 2}
        assert len(metrics) + len(trivalent) == len(G)
        adjacency = [[] for v in trivalent]
        for (v, i) in trivalent.items():
            for w in G[v]:
                prev = v
                while w not in trivalent:
                    metrics.discard(w)
                    (a, b) = G[w]
                    (prev, w) = (w, a if a != prev else b)
                if w == v:
                    return 0
                adjacency[i].append(trivalent[w])
        circles = 0
        while metrics:
            v = metrics.pop()
            circles += 1
            (prev, w) = (v, G[v][0])
            while w != v:
                metrics.remove(w)
                (a, b) = G[w]
                (prev, w) = (w, a if a != prev else b)
        return DIM ** circles * self.reduced(tuple((tuple(sorted(row)) for row in adjacency)))

    def cycles(self, G, size):

        def dfs(path):
            if len(path) == size:
                if path[0] in G[path[-1]] and path[-1] < path[1]:
                    yield list(path)
                return
            for w in G[path[-1]]:
                if w < path[0] and w not in path:
                    yield from dfs(path + [w])
        for v in reversed(range(len(G))):
            yield from dfs([v])

    def ext(self, G, seq):
        r = [(v, w) for (v, row) in enumerate(G) for w in row if v < w]
        for (a, b) in zip(seq, seq[1:] + seq[:1]):
            r.remove((min(a, b), max(a, b)))
        return r

    def fifth(self, h, p):
        ans = 0
        for i in range(5):
            (a, b, c, d, e) = p[i:] + p[:i]
            ans += 89 * self.run(h + [(a, 300), (b, 300), (c, 301), (d, 302), (e, 302), (300, 301), (301, 302)])
            ans += 12 * self.run(h + [(a, 300), (d, 300), (c, 301), (b, 302), (e, 302), (300, 301), (301, 302)])
            ans -= 66 * self.run(h + [(a, 300), (e, 300), (c, 301), (b, 302), (d, 302), (300, 301), (301, 302)])
            ans += 185 * self.run(h + [(a, b), (c, 300), (d, 300), (e, 300)])
            ans += 30 * self.run(h + [(a, c), (b, 300), (d, 300), (e, 300)])
        return ans

    def direct(self, G):
        for path in self.cycles(G, 5):
            l = [next((x for x in G[v] if x not in path)) for v in path]
            for i in range(5):
                if l[i] in G[l[(i + 2) % 5]]:
                    v = path[i:] + path[:i]
                    return (v, [v[0], v[2], v[1], v[3], v[4]])

    def switch(self, G, p, q):
        self.count['pentagon reductions'] += 1
        ext = self.ext(G, p)
        return self.fifth(ext, p) + self.fifth(ext, q) - self.run(ext + list(zip(q, q[1:] + q[:1])))

    @lru_cache(300000)
    def reduced(self, G):
        assert len(G) <= 14
        if not G:
            return 1
        self.count[len(G)] += 1
        for v in reversed(range(len(G))):
            for w in G[v]:
                if G[v].count(w) >= 2:
                    return 13858 * self.run(self.ext(G, [v, w]) + [(v, w)])
        tri = next(self.cycles(G, 3), None)
        if tri:
            return 2697 * self.run(self.ext(G, tri) + [(w, 120) for w in tri])
        sq = next(self.cycles(G, 4), None)
        if sq:
            h = self.ext(G, sq)
            (a, b, c, d) = sq
            ans = 0
            for (u, v, w, s, t) in [(b, c, d, 496, 965), (c, b, d, -348, 120), (d, b, c, 496, 965)]:
                ans += s * self.run(h + [(a, 120), (u, 120), (120, 121), (v, 121), (w, 121)])
                ans += t * self.run(h + [(a, u), (v, w)])
            return ans
        dr = self.direct(G)
        if dr:
            return self.switch(G, *dr)
        # one more rotation to reach direct pentagon
        for p in self.cycles(G, 5):
            for (i, j) in combinations(range(5), 2):
                q = p[:]
                (q[i], q[j]) = (q[j], q[i])
                L = [list(r) for r in G]
                for (a, b) in zip(p, p[1:] + p[:1]):
                    L[a].remove(b)
                    L[b].remove(a)
                for (a, b) in zip(q, q[1:] + q[:1]):
                    L[a].append(b)
                    L[b].append(a)
                if self.direct(L):
                    return self.switch(G, p, q)
            raise RuntimeError(('No two-step reduction', G, p))
        assert len(G) == 14
        self.count['Heawood'] += 1
        return self.heawood

    def calibrate(self):
        # Choose a fixed uncolored hexagon complement of the Fano graph.
        h = [(0, 3), (1, 5), (2, 7), (3, 8), (3, 9), (4, 11), (5, 12), (5, 13), (6, 12), (7, 11), (7, 13), (8, 10), (8, 13), (9, 11), (9, 12)]

        def half(left, right):
            ans = 0
            for (i, j) in [(0, 1), (1, 0)]:
                for (k, l) in [(0, 1), (1, 0)]:
                    ans += self.fifth(h + [(21, 22), (22, 23), (23, 24), (24, 25), (22, right[k]), (23, right[l]), (24, right[2])], [21, left[i], left[j], left[2], 25])
            return ans
        v = []
        for x in (0, 1, 157036919740266730200321584):
            self.reduced.cache_clear()
            self.heawood = x
            a = [0, 1, 4]
            b = [2, 10, 6]
            v.append(half(a, b) - half(b, a))
        print('overlap', v, 'slope', v[1] - v[0], flush=True)
        assert v[1] - v[0] == 54 and v[2] == 0
E = Eval()

def verify5():

    def C5(p):
        return [(30 + i, 30 + (i + 1) % 5) for i in range(5)] + [(30 + i, v) for (i, v) in enumerate(p)]

    def B5(p):
        for j in range(5):
            (a, b, c, d, e) = p[j:] + p[:j]
            for (x, y, z, t) in [(b, d, e, 89), (d, b, e, 12), (e, b, d, -66)]:
                yield (t, [(a, 20), (x, 20), (20, 21), (21, 22), (c, 21), (y, 22), (z, 22)])
            yield (185, [(a, b), (c, 20), (d, 20), (e, 20)])
            yield (30, [(a, c), (b, 20), (d, 20), (e, 20)])

    def pair(A, B):

        def label(i):
            return i + 30 if i > 10 else i
        return sum((c * d * E.run(g + [(label(x), label(y)) for (x, y) in h]) for (c, g) in A for (d, h) in B))
    (p, q) = ([0, 1, 2, 3, 4], [0, 1, 2, 4, 3])
    A = [(1, C5(p)), (1, C5(q))]
    B = list(B5(p)) + list(B5(q))
    x = pair(A, A)
    y = pair(A, B)
    z = pair(B, B)
    assert x == y == z == 60315403447894794439968
    alt = pair(A[:1], A[:1]) - 2 * pair(A[:1], B[:25]) + pair(B[:25], B[:25])
    assert alt == 8725440032651864545920
    assert E.count['pentagon reductions'] == 0
    print('fifth trace, squared residual and alternating norm', x - 2 * y + z, alt)
verify5()
E.calibrate()
m4 = [Q(269 * 9, 58275800174592), Q(367 * 3, 796435935719424)]
m5 = [Q(15 * 9, 2365173384863744), Q(401 * 3, 624405773604028416)]
m6 = [
    Q(775211 * 27, 27632239893345101414400),
    Q(537763 * 9, 71931545119184073523200),
    Q(43457 * 9, 20140832633371540586496),
    Q(1451 * 3, 2179743791490426470400),
    Q(229 * 3, 2664131300710521241600),
    Q(2221, 83920135972381419110400),
]
n = Q(47, 64)
b = Q(23, 4)

def C(*leaves):
    return [(i, i + 1) for i in range(len(leaves) - 1)] + [(j, -i) for (j, L) in enumerate(leaves) for i in L]

def metric(i, j):
    return [(-i, -j)]
circle = lambda N: [(i, (i + 1) % N) for i in range(N)] + [(i, -i - 1) for i in range(N)]
mom = {
    2: [(n / DIM, metric(1, 2))],
    3: [(n * b / (DIM * 13858), C([1, 2, 3]))],
    4: list(zip(m4, [metric(1, 2) + metric(3, 4), C([1, 2], [3, 4])])),
    5: list(zip(m5, [metric(1, 2) + C([3, 4, 5]), C([1, 2], [3], [4, 5])])),
    6: list(zip(m6, [
        metric(1, 2) + metric(3, 4) + metric(5, 6),
        metric(1, 2) + C([3, 4], [5, 6]),
        [(0, -1), (0, -2), (0, -3), (1, -4), (1, -5), (1, -6)],
        C([1, 2], [3], [4], [5, 6]),
        [(1, -1), (1, -2), (2, -3), (2, -4), (3, -5), (3, -6), (1, 0), (2, 0), (3, 0)],
        circle(6),
    ])),
}

@lru_cache(None)
def perms(k):
    dd = defaultdict(Q)
    for (c, g) in mom[k]:
        for sigma in permutations(range(-k, 0)):
            label = lambda i: sigma[-i - 1] if i < 0 else 70 + i
            dd[tuple(sorted((tuple(sorted([label(x), label(y)])) for (x, y) in g)))] += c / factorial(k)
    return dd.items()

@lru_cache(None)
def expect(g, k):
    if k == 1:
        return 0
    if k == 0:
        return E.run(g)
    return sum((c * E.run(g + e) for (e, c) in perms(k)))

@lru_cache(None)
def val(style, lengths):
    if style == 'tr' and lengths == (0,):
        return DIM + 1
    # Build all D_y insertions explicitly, then decide internal unit indices.
    edges = []
    external = []
    nx = 5

    def segment(a, b, m):
        nonlocal nx
        nodes = [a] + list(range(nx, nx + m)) + [b]
        external.extend([(i, -j - len(external) - 1) for (j, i) in enumerate(nodes[1:-1])])
        nx += m
        edges.extend(zip(nodes, nodes[1:]))
    forcing = []
    if style == 'AA':
        for l in lengths:
            segment(0, 1, l)
    elif style == 'AB':
        segment(0, 0, lengths[1])
        segment(0, 2, lengths[0])
        forcing = [2]
    elif style == 'BB':
        if lengths[0] == 0:
            return Q(3, 4)
        segment(2, 3, lengths[0])
        forcing = [2, 3]
    else:
        edges.extend(((i, (i + 1) % lengths[0]) for i in range(lengths[0])))
        external.extend(((i, -i - 1) for i in range(lengths[0])))

    def force(bits):
        G = external[:]
        counts = Counter()
        for ((a, b), bit) in zip(edges, bits):
            if bit:
                counts.update((a, b))
            else:
                G.append((a, b))
        if any((k == 2 for (v, k) in counts.items())):
            return 0
        coeff = 1
        k = len(external)
        for end in forcing:
            if counts[end]:
                coeff *= Q(1, 8)
            else:
                k += 1
                G.append((end, -k))
        return coeff * expect(tuple(G), k)
    return sum((force(t) for t in product([0, 1], repeat=len(edges))))

def coef(num, i):
    return comb(num, i) * Q(2, 3) ** (num - i) * Q(16, 3) ** i

@lru_cache(None)
def powered(style, ln):
    total = 0
    for r in product(*(range(n + 1) for n in ln)):
        u = 1
        for (n, k) in zip(ln, r):
            u *= coef(n, k)
        total += u * val(style, tuple(sorted(r)) if style == 'AA' else r)
    return total
W = {}
for (v, c) in [((3, 0, 0), 17), ((2, 1, 0), -17), ((1, 1, 1), 66), ((2, 0, 0), -212), ((1, 1, 0), 424)]:
    for t in permutations(v):
        W[t] = c
N = {1: 216, 2: 1}
aa = sum((c * d * powered('AA', tuple(sorted((i + j for (i, j) in zip(a, b))))) for (a, c) in W.items() for (b, d) in W.items()))
print('direct UU', aa, flush=True)
ab = 3 * 384 * sum((c * d * powered('AB', (i, j + k + l)) for ((i, j, k), c) in W.items() for (l, d) in N.items()))
print('direct UV', ab, flush=True)
bb = 384 ** 2 * sum((c * d * (3 * Q(3, 4) * powered('tr', (r + t,)) + 6 * powered('BB', (r + t,))) for (r, c) in N.items() for (t, d) in N.items()))
print('direct VV', bb, flush=True)
assert aa == ab == bb == 6223445587132416
d = DIM
A = 13858
eigen = [A, 2697, 845, 155, -7, -1]
sym = [True, True, False, True, True, False]
dimensions = [1, d, 21296876, 842609326, d * (d + 1) // 2 - d - 1 - 842609326, d * (d - 1) // 2 - 21296876]
# Scaled fourth-trace identity against the six pair eigenvalues
for (i, t) in enumerate(eigen):
    tau = 1 if sym[i] else -1
    assert t * t == (496 - 348 * tau) * t + 965 + 120 * tau + 496 * A * (i == 1) + 965 * d * (i == 0)
assert dimensions == [1, 196883, 21296876, 842609326, 18538750076, 19360062527]
assert sum(dimensions) == d * d

def addK(g, w, j):
    # Permute before K on dedicated first two positions, append vertices
    (x, y, z) = w
    if j == 1:
        (x, z) = (z, x)
    if j == 2:
        (y, z) = (z, y)
    l = len(g) + 10
    g.extend([(x, l), (y, l + 1), (l, l + 1)])
    return (l, l + 1, z)

def project(g, w, u, v, k):
    # w=(a,b), attach opposite pair u,v. k external label count.
    (a, b) = w
    x = 55
    y = 56
    test = lambda L: expect(tuple(g + L), k)
    I = test([(a, u), (b, v)])
    H = test([(a, v), (b, u)])
    SL = Q(I + H, 2)
    LL = Q(I - H, 2)
    J = Q(test([(a, b), (u, v)]), d)
    M = Q(test([(a, x), (b, x), (x, y), (u, y), (v, y)]), A)
    K = test([(a, x), (u, x), (x, y), (b, y), (v, y)])
    R = Q(K - test([(a, x), (v, x), (x, y), (b, y), (u, y)]) + 2 * LL, 1692)
    Z = LL - R
    # extract F by elimination after removing all known pieces
    F = Q(K - J * 13858 - M * 2697 - R * 845 + Z - 155 * (SL - J - M), -162)
    G = SL - J - M - F
    return [J, M, R, G, F, Z]

def traces(j):
    vals = 0
    for choices in product(range(3), repeat=j - 1):
        g = []
        start = [0, 1, 2]
        w = addK(g, start, 0)
        for i in choices:
            w = addK(g, w, i)
        for pi in permutations(start):
            vals += E.run(g + list(zip(pi, w)))
    return Q(vals, 6 * 3 ** (j - 1))

def h(j):
    den = 3 ** (j + 1)
    val = [0] * 6
    for choices in product(range(3), repeat=j + 1):
        g = []
        w = [0, 0, 1]
        for i in choices[:-1]:
            w = addK(g, w, i)
        c = choices[-1]
        opp = w[c]
        g.extend(((u, 6) for (i, u) in enumerate(w) if i != c))
        val = [a + b for (a, b) in zip(val, project(g, (0, 1), 6, opp, 0))]
    return [Q(v, dd * den) for (v, dd) in zip(val, dimensions)]

def mixed(k, i, j=0):
    val = [0] * 6
    for choice in product(range(3), repeat=i + j):
        g = []
        if k > 4:
            top = [4, 4, 5]
            for c in choice[:i]:
                top = addK(g, top, c)
        else:
            top = [4, 5]
        if k == 6:
            bot = [6, 6, 7]
            for c in choice[i:]:
                bot = addK(g, bot, c)
        else:
            bot = [6, 7]
        g.extend(((v, -t - 1) for (t, v) in enumerate(list(top) + list(bot))))
        val = [a + b for (a, b) in zip(val, project(g, (4, 5), 6, 7, k))]
    return [Q(v, dd * 3 ** (i + j)) for (v, dd) in zip(val, dimensions)]

def m6t(j):
    val = 0
    for choices in product(range(3), repeat=max(j - 1, 0)):
        w = [-1, -2, -3]
        g = []
        if j:
            w = addK(g, w, 0)
        for c in choices:
            w = addK(g, w, c)
        g.extend(((v, -t - 4) for (t, v) in enumerate(w)))
        val += expect(tuple(g), 6)
    return Q(val, 3 ** max(j - 1, 0))

def norm(k):
    return sum((c * expect(tuple(g), k) for (c, g) in mom[k]))
all_ts = [Q(d * (d + 1) * (d + 2), 6)] + [traces(j) for j in range(1, 8)]
print('traces', all_ts, flush=True)
all_gs = [h(j) for j in range(5)]
for pair in zip(*all_gs):
    print('pair', pair, flush=True)
e4 = mixed(4, 0)
assert e4 == [Q(47, 17158144), Q(529, 59444389888), 0, Q(147, 861943653376), Q(705, 33184830654976), 0]
assert e4[0] == n ** 2 / d and e4[1] == n * b * b / (d * A)
mix5 = [mixed(5, i) for i in range(2)]
mix6 = [[mixed(6, i, j) for j in range(2)] for i in range(2)]
assert mix6[0][1] == mix6[1][0]
moment_traces = [m6t(j) for j in range(4)]
assert moment_traces[0] == n ** 3
sq5 = norm(5)
sq6 = norm(6)
print('e4', e4, 'm6t', moment_traces, 'squared', sq5, sq6, flush=True)
coeff = [[2697], [-Q(18405310, 3), Q(17843, 3)], [899], [Q(2837, 3)], [-Q(401233, 3), Q(3140, 3)], [899]]
tH = all_ts[:]
mH = moment_traces[:]
for (r, q) in enumerate(coeff):
    degree = len(q)
    g = [z[r] for z in all_gs]
    for t in range(5 - degree):
        assert g[t + degree] == sum((c * g[t + i] for (i, c) in enumerate(q)))
    assert g[0] > 0 and (degree == 1 or g[0] * g[2] > g[1] ** 2)
    t = [1] if degree == 1 else [2, q[1]]
    while len(t) < 8:
        t.append(sum((c * y for (c, y) in zip(q, t[-degree:]))))
    for k in range(8):
        tH[k] -= dimensions[r] * t[k]
    v = [z[r] for z in mix5[:degree]]
    assert v[0] == b * e4[r]
    if e4[r] == 0:
        assert v == [0] and mix6[0][0][r] == 0
        continue
    for i in range(degree):
        for j in range(degree):
            assert mix6[i][j][r] == v[i] * v[j] / e4[r]
    # write M5 = sum_i H_i(alpha), M6=M5M5*/e, and compute HS directly
    if degree == 1:
        alpha = [v[0] / g[0]]
    else:
        det = g[0] * g[2] - g[1] ** 2
        alpha = [(g[2] * v[0] - g[1] * v[1]) / det, (g[0] * v[1] - g[1] * v[0]) / det]
    while len(g) < 6:
        g.append(sum((c * y for (c, y) in zip(q, g[-degree:]))))

    def cs(j):
        return sum((x * y * g[i + k + j] for (i, x) in enumerate(alpha) for (k, y) in enumerate(alpha)))
    sq5 -= dimensions[r] * cs(0)
    sq6 -= dimensions[r] * (cs(0) / e4[r]) ** 2
    for j in range(4):
        mH[j] -= dimensions[r] * cs(j) / e4[r]
print('after pair projections', tH, mH, sq5, sq6, flush=True)
assert sq5 == 0
lams = [-7, 41, 73, 119]
ranks = [1109944460516150, 125510727015275, 36173193327999, 293553734298]
gains = [Q(1377, 8325410314720378880), 0, Q(69, 12136166639534080), 0]
for j in range(8):
    assert tH[j] == sum((n * l ** j for (n, l) in zip(ranks, lams)))
for j in range(4):
    assert mH[j] == sum((n * l ** j * a for (n, l, a) in zip(ranks, lams, gains)))
assert sq6 == sum((n * a ** 2 for (n, a) in zip(ranks, gains)))
assert d * (d + 1) // 2 + ranks[0] + ranks[2] == 1146137035400435

def test_relations(k, product_rule):
    # Contract the first two slots on both sides of the squared norm. One
    # side needs k(k-1) ordered placements only. The other side is symmetric.
    scale = b if product_rule else n
    new_rank = k - 1 if product_rule else k - 2
    square = Q(0)
    cross = Q(0)
    for (coef, g0) in mom[k]:
        for (i, j) in permutations(range(-k, 0), 2):
            other = sorted(set(range(-k, 0)) - {i, j})

            def repl(w):
                if w >= 0:
                    return w
                if w == i:
                    return 50
                if w == j:
                    return 51
                return -3 - other.index(w)
            g = [(repl(a), repl(z)) for (a, z) in g0]
            partial = g + ([(50, 52), (51, 52)] if product_rule else [(50, 51)])
            squared = partial + ([(52, 53), (-1, 53), (-2, 53)] if product_rule else [(-1, -2)])
            square += coef * expect(tuple(squared), k)
            up = 1 if product_rule else 2
            left = [(a if a >= 0 else a + up, z if z >= 0 else z + up) for (a, z) in partial]
            if product_rule:
                left.append((52, -1))
            cross += coef * expect(tuple(left), new_rank)
    target = norm(new_rank) if new_rank >= 2 else Q(new_rank == 0)
    residual = (square - 2 * scale * cross) / (k * (k - 1)) + scale ** 2 * target
    assert residual == 0, (k, product_rule, residual)
    return residual
for degree in range(2, 7):
    print('direct norm and product residuals', degree, test_relations(degree, False), test_relations(degree, True), flush=True)
print('Verified final rank', d * (d + 1) // 2 + ranks[0] + ranks[2])
