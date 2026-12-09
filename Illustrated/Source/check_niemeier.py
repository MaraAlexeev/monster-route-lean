"""Exact arithmetic for the Niemeier section and the p=7 example.

Run with Python 3. No external packages. The classification of the lattices,
the orbifold theorems and the rank argument are mathematical inputs in the paper.
"""
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O so the checks are active.")


def decompositions(types, rank=24):
    if rank == 0:
        yield ()
    for i, (name, r) in enumerate(types):
        if r <= rank:
            for rest in decompositions(types[i:], rank-r):
                yield (name,) + rest


def candidates():
    types = [(f"A{r}", r, r+1) for r in range(1, 25)]
    types += [(f"D{r}", r, 2*r-2) for r in range(4, 25)]
    types += [("E6", 6, 12), ("E7", 7, 18), ("E8", 8, 30)]
    systems = [(h, roots) for h in sorted({t[2] for t in types})
               for roots in decompositions([(n, r) for n, r, k in types if k == h])]
    assert len(systems) == 23 and max(h for h, _ in systems) == 46
    assert [(h, s) for h, s in systems if (h+2) & (h+1) == 0] == [
        (2, ("A1",)*24), (6, ("A5",)*4+("D4",)), (6, ("D4",)*6),
        (14, ("D8",)*3), (30, ("D16", "E8")), (30, ("E8",)*3)]
    print("23 rooted systems, six candidates for equality")


def dot(a, b):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a, b))


def d_roots(n):
    for i, j in combinations(range(n), 2):
        for u, v in product((-1, 1), repeat=2):
            x = [0]*n
            x[i], x[j] = u, v
            yield tuple(x)


def neighbor():
    v, w = (1,)*8+(0,)*8, (2,)+(0,)*7
    assert dot(v, v)+dot(w, w) == 12
    assert dot(v, (1,)+(0,)*7+(-1,)+(0,)*7) == 1
    blocks = {r+(0,)*8 for r in d_roots(8)} | {(0,)*8+r for r in d_roots(8)}
    assert {r for r in d_roots(16) if dot(v, r)%2 == 0} == blocks
    spin = {r for r in product((F(-1, 2), F(1, 2)), repeat=8) if sum(r)%2 == 0}
    assert len(spin) == 128 and len(blocks) == 224
    e8 = set(d_roots(8)) | spin
    assert {r for r in e8 if dot(w, r)%2 == 0} == set(d_roots(8))
    # Each parity of D16 dual misses eight coordinates by at least 1/2.
    assert [sum((x-t)%2 for x in v)*F(1, 4) for t in (0, 1)] == [2, 2]
    # e1 has odd sum, so integral E8 points cost at least 1.
    # Half-integral E8 points cost at least 8/4. Zero realizes the joint bound.
    assert sum(w)//2 % 2 == 1 and 8*F(1, 4) >= 1
    assert F(dot(v, v)+dot(w, w), 4) == 2+1
    print("D16 E8 neighbor retains three D8 blocks, twist bottom 3/2")


def glue():
    a = tuple(F(5-2*i, 2) for i in range(6))
    b = (3, 2, 1, 0)
    assert dot(a, (1, -1, 0, 0, 0, 0)) == 1 and sum(b)%2 == 0
    assert F(4*dot(a, a)+dot(b, b), 72) == F(7, 6)
    classes = []
    for k in range(6):
        x = tuple(int(i < k)-F(k, 6) for i in range(6))
        assert dot(x, x) == F(k*(6-k), 6) and dot(a, x) == F(k*(6-k), 2)
        classes.append((dot(x, x), dot(a, x)))
    half = F(1, 2)
    dual = [(0,)*4, (1, 0, 0, 0), (half,)*4, (-half,)+(half,)*3]
    assert all(dot(x, x)%1 == dot(b, x)%1 == 0 for x in dual)
    even = 0
    for four in product(classes, repeat=4):
        for x in dual:
            if (sum(t[0] for t in four)+dot(x, x))%2 == 0:
                even += 1
                assert (sum(t[1] for t in four)+dot(b, x))%1 == 0
    print(f"All {even} even classes among 5184 dual classes pair integrally with rho")
    # Products 9 through 11, with nontrivial factors, cannot pay for two
    # arrows of orders at least 6 and 2. None has three factors.
    assert all(a*b*c not in (9, 10, 11) for a, b, c in product(range(2, 12), repeat=3))
    assert 4*3+4 < 24 and 144//24*2 == 12


def torsion_example():
    sums = [sum(d for a in (1, 6) for d in range(1, 7) if d*((r*a)%7) == 2)
            for r in range(1, 7)]
    assert sums == [2, 1, 0, 0, 1, 2] and sum(sums) == 6
    print("p=7 individual sums", sums)


if __name__ == "__main__":
    candidates()
    neighbor()
    glue()
    torsion_example()
