# SPDX-License-Identifier: Apache-2.0
"""Finite controls for 'Can five switches detect a moved point?'

Run with Python 3. No dependencies for the three reflection calculations.
Optional: add --bimonster with mmgroup 1.0.8 installed for a distinctly
separate comparison on one labelled patch in the existing Bimonster.
"""
from collections import deque
from itertools import product
import sys

# a,b,c,d,e,x in clockwise order, with z touching x alone.
# P_i=i, L_j=13+j. Point i is on line j iff i+j mod 13 is 0,1,3 or 9.
labels = (12, 14, 0, 13, 1, 15, 7)
edges = {tuple(sorted((i, (i+1) % 6))) for i in range(6)} | {(5, 6)}
assert edges == {(i,j) for i,a in enumerate(labels) for j,b in enumerate(labels)
                 if i < j and (a < 13) != (b < 13) and (a+b) % 13 in (0,1,3,9)}


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def check_model(p, small):
    if small:
        assert p == 3
        # Coordinates of roots in order 0,13,1,15,12,7,14.
        r = [tuple(int(k==i)-int(k==i+1) for k in range(6)) for i in range(5)]
        r += [(0,0,0,0,1,1),(0,1,1,1,1,-1)]
        roots = [r[j] for j in [4,6,0,1,2,3,5]]
        def form(v,w):
            return sum(a*b for a,b in zip(v,w)) % p
    else:
        # The corresponding seven basis roots in the 26-node construction.
        # Each reflection sends a vector of this span back into the span.
        roots = basis(7)
        def form(v,w):
            return (2*sum(a*b for a,b in zip(v,w))
                    - sum(v[i]*w[j]+v[j]*w[i] for i,j in edges)) % p

    def line(v):
        return min(tuple(a % p for a in v), tuple(-a % p for a in v))

    def step(v,i):
        u = roots[i]
        b = form(v,u)
        return tuple((a-b*c) % p for a,c in zip(v,u))

    for i, r in enumerate(roots):
        assert form(r,r) == 2 % p
        for j in range(i):
            assert bool(form(r,roots[j])) == ((j,i) in edges)

    def orbit(seed, gens):
        words = {line(seed): ()}
        q = deque(words)
        while q:
            v = q.popleft()
            for i in gens:
                y = line(step(v,i))
                if y not in words:
                    words[y] = words[v]+(i,)
                    q.append(y)
        return words

    inside = orbit(roots[0],range(6))
    outer = orbit(roots[6],range(6))
    whole = orbit(roots[0],range(7))
    # Count lines since each reflection has exactly its root line as
    # displacement in the ambient action. In the full plane over F2 we
    # must ensure the restricted radical does not give the identity.
    if not small:
        for v in whole:
            def pairing(j):
                return (2*sum(v[i] for i,a in enumerate(labels) if a==j)
                        - sum(v[i] for i,a in enumerate(labels) if
                              (a<13)!=(j<13) and (a+j)%13 in (0,1,3,9))) % p
            assert any(pairing(j) for j in range(26))
    # A braid with distinct mirrors means the product has exact order 3.
    # For roots of squared length 2 this is equivalent here to pairing +/-1.
    z0 = line(roots[6])
    def responds(v):
        return any(v != line(r) and form(v,r) in (1,p-1) for r in roots[:5])
    assert not responds(z0)
    # In characteristic five, noncommutation alone detects every move.
    if p == 5:
        assert all(any(form(u,v) for u in roots[:5]) for v in outer if v != z0)
    misses = [v for v in outer if not responds(v)]
    counts = len(inside), len(outer), len(misses), len(whole)
    def apply(v,w):
        for i in w:
            v = step(v,i)
        return v
    # x=(AC), with x (16) representing e_6-e_1. Adjacent swaps are 0..4.
    t = (5,0,1,2,3,4,3,2,1,0)
    fan = ()
    for i in range(5):
        walk = tuple(range(i))
        fan += walk[::-1]+t+walk
    failed = []
    for name,w in [('Move 1', t+t), ('Move 2',fan)]:
        y = line(apply(z0,w))
        print('  ', name, 'unchanged' if y==z0 else 'detected' if responds(y) else 'missed')
        if y != z0 and not responds(y):
            failed.append(name)
    assert failed == ([] if small else ['Move 1' if p == 5 else 'Move 2'])
    if small:
        for v in product(range(3), repeat=6):
            assert apply(v,(0,5,2,1,4,3)*4) == v
            assert apply(v,(5,4,3,2,0,6)*5) == tuple(-a % 3 for a in v)
    return counts, (inside, outer, whole, line, step, roots, form)


def compare(data):
    from mmgroup.bimm import P3_BiMM as P
    inside, outer, whole, line, step, roots, form = data
    g = [P([a]) for a in labels]

    def conjugate(i, w):
        x = g[i]
        for j in w:
            x = g[j] * x * g[j]
        return x

    # Store one actual element at each line. Verify every labelled transition.
    elems = {v: conjugate(0,w) for v,w in whole.items()}
    for i,r in enumerate(roots):
        assert elems[line(r)] == g[i]
    for v,x in elems.items():
        for i,s in enumerate(g):
            assert s*x*s == elems[line(step(v,i))]
    # Test distinctness in the external group directly.
    seen = []
    for x in elems.values():
        assert all(x != y for y in seen)
        seen.append(x)
    assert all(conjugate(6,w) == elems[v] for v,w in outer.items())
    for v in outer:
        for i in range(5):
            assert (elems[v]*g[i]).order() == (3 if form(v,roots[i]) else 2)
    print("mmgroup: 126 distinct involutions, 882 transitions and 405 product orders agree.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    print("triangle switches / positions of z / no braid with first five / seven-switch orbit")
    for p, small, expected in [(2,False,(30,32,2,63)), (3,False,(45,243,3,378)),
                                (5,False,(75,3125,243,7750)), (3,True,(45,81,1,126))]:
        counts, data = check_model(p,small)
        print("F%d" % p, "six coordinates" if small else "full plane", counts)
        assert counts == expected

    if '--bimonster' in sys.argv:
        compare(data)
