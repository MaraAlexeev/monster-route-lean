# SPDX-License-Identifier: Apache-2.0
"""Elementary checks for Singer.md. Standard Python only. Run python3 -B certificate.py."""
from collections import deque

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

N = range(26)
D = {0, 1, 3, 9}
def neighbors(i, j):
    return (i < 13) != (j < 13) and (i + j) % 13 in D

A = [{j for j in N if neighbors(i, j)} for i in N]

def free(c):
    return len(c) == len(set(c)) == 12 and all(
        A[v] & set(c) == {c[i-1], c[(i+1)%12]} for i, v in enumerate(c))

def times(*ps):
    """Product in right action order."""
    return tuple(apply(i, ps) for i in range(len(ps[0])))

def apply(i, ps):
    for p in ps:
        i = p[i]
    return i

def inverse(p):
    return tuple(p.index(j) for j in range(len(p)))

def power(p, n):
    if n < 0:
        return power(inverse(p), -n)
    return tuple(range(len(p))) if n == 0 else times(*([p]*n))

def conj(p, q):
    return times(inverse(q), p, q)

def sw(n, i):
    j = (i + 1) % n
    return tuple(j if k == i else i if k == j else k for k in range(n))

def check_action(p):
    assert sorted(p) == list(N)
    assert all({p[j] for j in A[i]} == A[p[i]] for i in N)

def relabel(c, p):
    return tuple(p[v] for v in c)

def shift(delta):
    return tuple((v-delta) % 13 if v<13 else 13+(v+delta)%13 for v in N)

# Indices 13+j are lines L_j. The 12-gon and its extra vertices.
C = (0, 14, 12, 17, 10, 25, 1, 21, 6, 20, 7, 22)
B = (13, 8, 23, 9, 19, 4)
F = (3, 11, 18, 24)
W = {
    2:  (0, 13, 1, 25, 2, 24, 11, 18, 8, 19, 7, 22),
    5:  (0, 13, 1, 25, 10, 17, 5, 24, 11, 18, 8, 14),
    15: (0, 13, 1, 15, 12, 17, 10, 19, 8, 18, 4, 22),
    16: (0, 16, 10, 25, 1, 21, 8, 18, 9, 20, 7, 22)
}
a = (12, 6, 5, 3, 8, 2, 7, 0, 9, 4, 1, 11, 10,
     23, 17, 16, 15, 25, 18, 13, 22, 20, 14, 19, 24, 21)
h = tuple(3*(v%13)%13 + 13*(v>=13) for v in N)
t = shift(1)
for p in (a, h, t):
    check_action(p)
assert free(C)
assert set(C+B+F+tuple(W)) == set(N)
assert all(A[v].isdisjoint(C) and a[v] == v for v in F)
c = lambda i: C[i % 12]
b = lambda i: B[i % 6]
edge = [sw(12, i) for i in range(12)]
r = times(*edge[10::-1])
rot = power(r, 2)
assert all(conj(edge[i], rot) == edge[(i+2)%12] and a[c(i)] == c(i+2)
           for i in range(12))
for i in range(6):
    assert A[b(i)] & set(C) == {c(i), c(i+6)}
    assert a[b(i)] == b(i+2)
    outward = list(range(6, 1, -1))
    other = list(range(8, 13))
    second = (b(i), *(c(i+j) for j in outward), b(i+2),
              *(c(i+j) for j in other))
    assert free(second)
    g2 = times(*[edge[j] for j in (1,2,3,4,5,11,10,9,8,7)])
    assert conj(edge[0], g2) == edge[6]
    g = times(*[edge[(j+i)%12] for j in outward+other[::-1]])
    block = {(i+k)%12 for k in range(1,7)}
    assert {g[j] for j in block} == {rot[j] for j in block}
for v, cycle in W.items():
    assert set(W) & set(cycle) == {v}
    assert free(cycle) and free(relabel(cycle, a))
print("Cycle rotation verified on 12 + 4 + 6 + 4 nodes.")

assert times(conj(a, h), inverse(a)) == t
alpha = C[10::-1]*2
singer = relabel(alpha, h) + alpha[::-1]
assert len(singer) == 44
def word(s):
    letters = dict(a=a, A=inverse(a), t=t, T=inverse(t))
    return times(*(letters[k] for k in s))
assert word('TTataaTAA') == h
z = word('taTaTT')
b0 = times(power(t, -7), a)
assert conj(b0, h) == b0
assert conj(h, z) == inverse(h)
assert conj(b0, z) == times(h, h, b0)
assert power(h, 3) == tuple(N)
assert conj(t, h) == power(t, 3)
print("Singer action, multiplier and central correction checked on labels.")
print("44-node word", singer)

# The right-action S5 formula x y x^-1 y^-1 x for P_i P_{i+1}.
s0, s1, s2, s3 = [sw(5, j) for j in range(4)]
x, y = times(s3, s2), times(s1, s0)
assert times(x,y,inverse(x),inverse(y),x) == times(s3,s1)
for i in range(13):
    path = (13+(-i-1)%13, (i+1)%13, 13+(-i)%13, i)
    assert all(neighbors(u,v) == (abs(j-k) == 1)
               for j,u in enumerate(path) for k,v in enumerate(path))
print("A4 point-pair word verified.")

def orbit(seed, images):
    done = {seed}
    queue = deque(done)
    while queue:
        for w in images(queue.popleft()):
            if w not in done:
                done.add(w)
                queue.append(w)
    return done
diagram_group = orbit(tuple(N), lambda p: (times(p,a),times(p,t)))
assert len(diagram_group) == 5616 and len(diagram_group) // 13 == 432
def subset_orbit(seed):
    return orbit(frozenset(seed), lambda vals: (frozenset(p[v] for v in vals) for p in (a,t)))
def cycles(path):
    """All induced 12-cycles rooted at their smallest node."""
    if len(path) == 12:
        if path[1] < path[-1] and path[-1] in A[path[0]]:
            assert free(path)
            yield frozenset(path)
        return
    for v in A[path[-1]]:
        if v <= path[0] or v in path:
            continue
        earlier = path[1:-1] if len(path) == 11 else path[:-1]
        if A[v].isdisjoint(earlier):
            yield from cycles(path+[v])

all_cycles = {cy for v in range(13) for cy in cycles([v])}
assert len(all_cycles) == 468 and subset_orbit(C) == all_cycles
sizes = [len(subset_orbit(pair)) for pair in ((0,1),(13,14),(0,13),(0,15))]
assert sizes == [78,78,52,117] and sum(sizes)==325
print("Paired-node orbit sizes", sizes, "and one free cycle orbit of",len(all_cycles))

# Optional comparison only. The deductions above use no Monster elements.
if __name__ == "__main__":
    from sys import argv
    if "--model" in argv:
        from importlib.metadata import version
        from mmgroup.bimm import Norton_generators, P3_BiMM
        assert version("mmgroup") == "1.0.8"
        _, _, u, _, x = Norton_generators(check=True)
        u1, u2, flip = P3_BiMM(singer).decompose()
        x1, x2, flip2 = P3_BiMM([0, 13]).decompose()
        assert flip == flip2 == 0 and u1 == u2 == u and x1 == x
        print("The two components of the Singer word equal Norton's u.")
        print("The first component of the incident product equals Norton's x.")
