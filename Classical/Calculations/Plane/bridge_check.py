# SPDX-License-Identifier: Apache-2.0
"""Elementary checks for RingReflection.md. Run with python3 -B bridge_check.py."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

points, lines, nodes = range(13), range(13, 26), range(26)
A = [{j for j in nodes if (i < 13) != (j < 13)
      and (i+j) % 13 in (0, 1, 3, 9)} for i in nodes]


def ring(seq):
    assert len(seq) == len(set(seq)) == 12
    for i, v in enumerate(seq):
        assert A[v] & set(seq) == {seq[i-1], seq[(i+1) % 12]}, (seq, v)


def move(seq, indices, word):
    """Move gap labels along the indicated swaps of one ring."""
    out = list(indices)
    for s in word:
        i = seq.index(s)
        j = (i+1) % 12
        out = [j if k == i else i if k == j else k for k in out]
    return tuple(out)


def reverse_word(path):
    return tuple(s for k in range(1, len(path)+1) for s in reversed(path[:k]))


def end_word(path):
    return path + path[-2::-1]


m, c, x, b, d, e = 18, 3, 11, 24, 16, 15
pencils = {11: (24, 16, 15), 4: (23, 22, 25), 8: (19, 21, 14), 9: (13, 17, 20)}
Z = (x, b, d, e)*3 + (c, b, x, d, e, x, b, c)
w = {y: (u, y, v, u, y, u) for y, (_, u, v) in pencils.items() if y != x}
assert A[m] == set(pencils)
for y, (l, u, v) in pencils.items():
    assert A[y] == {l, u, v, m} and A[y] & A[c] == {l}
for a, f in product((Z, *w.values()), repeat=2):
    if a != f:
        assert not (set(a) & set(f))
        assert all(not (A[i] & set(f)) for i in a)

# The two arcs on the first ring and the same five-switch arc on the second.
P = (22, 4, 25, 1, 21, 8, 14)
I = (12, 17, 9, 20, 7)
J = (3, 24, 11, 16, 0)
C = I + (19,) + J + (14,)
ring(P+I)
ring(C)
assert A[e] & set(C) == {C[0], C[4], C[8]}
assert A[e] & set(P) == {1} and not (A[1] & set(w[9]))
assert move(P+I, range(8), w[4]+w[8]) == (3, 2, 1, 0, 7, 6, 5, 4)
assert move(P+I, (3, 4), w[4]+w[8]) == (0, 7)
h, L, D = end_word(I), reverse_word(J), reverse_word(C[1:4])
assert move(P+I, range(12), h) == move(P+I, range(12), end_word(P))
R = tuple((5-i) % 12 for i in range(12))
assert move(C, range(12), h+D+L) == R
assert move(C, range(12), L) == tuple(range(6)) + tuple(range(11, 5, -1))
assert not (A[e] & set(D))
print("Pencils, first end swap, braid and three factors of the fold verified.")

# Compare g on the auxiliary ring and the original ring, using right actions.
rf = {v: C[(4-i) % 12] for i, v in enumerate(C)}
for i, v in enumerate(C):
    assert {R[i], R[(i+1) % 12]} == {(4-i) % 12, (5-i) % 12}
aux = (22, 0, 16, 11, 24, 3, 23, 12, 17, 9, 20, 7)
ring(aux)
g = aux[1:6] + aux[:6:-1]
assert set(move(aux, (0, 1), g)) == {6, 7}
assert A[22] & set(C) == {C[4], C[10]}
block = set(range(5, 11))
assert set(move(C, block, g)) == {R[j] for j in block} == {7, 8, 9, 10, 11, 0}
assert A[8] & set(C) == {C[5], C[11]}
assert {R[j] for j in range(6, 12)} == set(range(6, 12))
assert all(not A[v] & set(C) for v in (1, 25, 4))
rf.update({1: 1, 25: 25, 4: 4, 22: 23, 8: 8})
before = (15, 1, 25, 4, 22, 0, 14, 8, 19, 3, 24, 11)
after = (15, 1, 25, 4, 23, 3, 19, 8, 14, 0, 16, 11)
ring(before)
ring(after)
assert before[0] == after[0] == e
assert tuple(rf[v] for v in before[1:]) == after[1:]
print("Block comparison and both rings determining switch 15 verified.")

# Independent finite-tree computation. Compare roots and full reflection matrices.
tree = J + (e,)
assert [A[i] & set(tree) for i in tree] == [
    {24}, {3, 11}, {24, 16, 15}, {11, 0}, {16}, {11}]


def root(i, word):
    r = {j: int(j == i) for j in tree}
    for s in word:
        r[s] = sum(r[j] for j in A[s] if j in r) - r[s]
    return tuple(r[j] for j in tree)


def conjugate_matrix(i, word):
    return tuple(root(j, word[::-1]+(i,)+word) for j in tree)


for i, j in ((c, c), (b, b), (x, x), (d, e), (e, d)):
    assert conjugate_matrix(i, Z) == conjugate_matrix(j, ())
assert all(root(i, Z+Z) == root(i, ()) for i in tree)
assert root(e, L) == (1, 2, 3, 2, 1, 1)
assert root(e, L+(e,)) == root(0, Z) == (1, 2, 3, 2, 1, 2)
assert conjugate_matrix(e, L+(e,)) == conjugate_matrix(0, Z)
print("D5 action and the E6 identity on all six basis vectors verified.")

# Verify the projective orbits directly, independently of the abstract argument.
coords = [(0, 1, 1), (0, 2, 1), (1, 0, 1), (0, 0, 1), (1, 1, 0),
          (2, 0, 1), (1, 1, 1), (1, 2, 1), (1, 2, 0), (0, 1, 0),
          (2, 1, 1), (1, 0, 0), (2, 2, 1)]
labels = {tuple(k*a % 3 for a in v): i for i, v in enumerate(coords) for k in (1, 2)}
line_label = {frozenset(A[j]): j for j in lines}
assert len(labels) == 26
assert {frozenset(i for i, p in enumerate(coords) if sum(a*b for a, b in zip(p, v)) % 3 == 0)
        for v in coords} == set(line_label)


def extend(p):
    return tuple(p) + tuple(line_label[frozenset(p[i] for i in A[j])] for j in lines)


H = extend([labels[-u % 3, -v % 3, z] for u, v, z in coords])
assert H == (1, 0, 5, 3, 4, 2, 12, 10, 8, 9, 7, 11, 6,
             13, 21, 16, 15, 20, 18, 19, 17, 14, 25, 23, 24, 22)
triples, outside, turns = set(), set(), {}
count = 0
for matrix in product(range(3), repeat=9):
    if next((v for v in matrix if v), 0) != 1:
        continue
    a1, a2, a3, b1, b2, b3, c1, c2, c3 = matrix
    if (a1*(b2*c3-b3*c2) - a2*(b1*c3-b3*c1) + a3*(b1*c2-b2*c1)) % 3 == 0:
        continue
    p = extend([labels[(a1*u+a2*v+a3*z) % 3, (b1*u+b2*v+b3*z) % 3,
                       (c1*u+c2*v+c3*z) % 3] for u, v, z in coords])
    assert len(set(p)) == 26
    count += 1
    triple = (p[m], p[c], p[x])
    triples.add(triple)
    if triple == (m, c, x):
        assert all(p[H[i]] == H[p[i]] for i in nodes)
        outside.add(p[0])
    perm = [None] * 26
    for i in nodes:
        perm[p[i]] = p[H[i]]
    assert turns.setdefault(triple[:2], perm) == perm
assert count == 5616 and len(triples) == 468 and len(turns) == 117
assert triples == {(o, p, t) for o in lines for p in points if p not in A[o] for t in A[o]}
assert outside == set(points)-A[m]-A[b] == {0, 1, 6, 7, 10, 12}
dual = tuple((v+13) % 26 for v in nodes)
for (o, p), turn in turns.items():
    assert turns[dual[p], dual[o]] == [dual[turn[dual[i]]] for i in nodes]
print("All 5,616 projectivities, 468 triples, six off-line points and 117 dual turns verified.")

finish = [
    (2, 25, 4, 22, 7, 15, 11, 16, 6, 21, 8, 14),
    (5, 17, 9, 20, 7, 15, 11, 16, 0, 14, 8, 21),
    (18, 9, 17, 12, 15, 1, 21, 6, 16, 0, 22, 4),
    (13, 1, 21, 8, 14, 12, 17, 10, 16, 11, 24, 3),
    (19, 3, 24, 11, 16, 0, 14, 12, 17, 9, 20, 7),
    (23, 3, 24, 11, 15, 1, 21, 8, 14, 0, 22, 4)]
known = set(Z).union(*w.values(), outside)
assert known == {H[i] for i in known}
assert set(nodes)-known == {seq[0] for seq in finish}
for seq in finish:
    ring(seq)
    ring(tuple(H[j] for j in seq))
    assert set(seq[1:]) <= known
print("The six closing rings and their half-turn images verified.")
