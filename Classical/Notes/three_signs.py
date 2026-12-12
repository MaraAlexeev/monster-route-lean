"""Finite checks for the three-sign and icosahedron notes. Python 3.9+, no packages.
Run without -O. These checks do not prove the VOA hypotheses.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import gcd

if not __debug__:
    raise RuntimeError("These checks use Python assertions; run without -O.")


def twisted_test():
    # S D S in Q[sqrt(2)], using (a,b) for a+b sqrt(2). Entries below give 2S.
    u, v, z = (1, 0), (0, 1), (0, 0)
    s = [[u, u, v], [u, u, (0, -1)], [v, (0, -1), z]]
    for i, j in product(range(3), repeat=2):
        x = y = 0
        for k, sign in enumerate((1, 1, -1)):
            a, b = s[i][k]
            c, d = s[k][j]
            x += sign * (a*c + 2*b*d)
            y += sign * (a*d + b*c)
        assert (x, y) == (4 * int(j == (1, 0, 2)[i]), 0)
    weights = {"0": 0, "p": 8, "s": 1}  # sixteenths
    flip = {"0": "p", "p": "0", "s": "s"}
    candidates = set()
    for t in product(weights, repeat=3):
        start = sum(weights[a] for a in t)
        end = sum(weights[flip[a]] for a in t)
        if end <= 16 and (16 - end + start) % 16 == 0:
            d = (16 - end + start) // 16
            candidates.add((d, "".join(sorted(t))))
    assert candidates == {(1, "sss"), (1, "0ps"), (2, "pps")}
    print("Twisted weight-one sources (p = fermion, s = spin):", sorted(candidates))


def glue(blocks):
    # All words with common y and sum of x_i zero. Nonsingular costs one.
    counts = Counter()
    hyperplane = 0
    for xs in product(range(16), repeat=blocks-1):
        last = 0
        for x in xs:
            last ^= x
        for y in range(16):
            cost = 0
            for x in xs + (last,):
                if x or y:
                    cost += 2 - (bin(x & y).count("1") % 2)
            counts[cost] += 1
            # lambda/2 has nonsingular class (1,1) in the first block.
            # Polar pairing with (x,y) is the low bit of x+y.
            if blocks == 3 and not ((xs[0] ^ y) & 1):
                hyperplane += 1
    assert counts[0] == 1 and sum(counts.values()) == 2**(4*blocks)
    assert all(cost % 2 == 0 for cost in counts)
    assert (counts[2] > 0) == (blocks == 2)
    if blocks == 3:
        assert hyperplane == 2048
        for index in (sum(counts.values()), hyperplane):
            disc = 2**24 // index**2
            assert disc in (1, 4) and 2**24 == disc * index**2
            print(f"Glue index {index}, discriminant order {disc}")
    print(blocks, "blocks, minimum squared length by glue class:", dict(sorted(counts.items())))


# Simple-root coordinates for finite E8, numbered 1,...,8 after deleting node 0.
edges = [(i, i+1) for i in range(7)] + [(5, 8)]
marks = (1, 2, 3, 4, 5, 6, 4, 2, 3)
names = ("1A", "2A", "3A", "4A", "5A", "6A", "4B", "2B", "3C")
overlaps = (256, 32, 13, 8, 6, 5, 4, 0, 4)


def cartan(a):
    x = [2*n for n in a]
    for i, j in edges:
        if i:
            x[i-1] -= a[j-1]
            x[j-1] -= a[i-1]
    return tuple(x)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def roots():
    seen = set()
    todo = [tuple(int(i == j) for i in range(8)) for j in range(8)]
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        cx = cartan(x)
        assert dot(cx, x) == 2
        for i, k in enumerate(cx):
            if k:
                todo.append(x[:i] + (x[i] - k,) + x[i+1:])
    assert len(seen) == 240 and marks[1:] in seen
    for x in seen:
        cx = cartan(x)
        hist = Counter(dot(cx, y) for y in seen)
        assert hist == {-2: 1, -1: 56, 0: 126, 1: 56, 2: 1}
        for power, target in ((2, Q(1, 2)), (4, Q(3, 5))):
            assert sum(Q(v*t**power, 240) for t, v in hist.items()) == target
    assert 56 * Q(1, 32)**2 == Q(7, 4) * Q(1, 32) == Q(15, 256) - 4*Q(1, 32)**2
    return seen


def phase_test(rs):
    # Twice the real part, aggregated in conjugate pairs. At order five
    # all four nonzero residue counts must coincide to use the rational sum.
    cos2 = {1: (2,), 2: (2, -2), 3: (2, -1, -1),
            4: (2, 0, -2, 0), 6: (2, 1, -1, -2, -1, 1)}
    def evaluate(i, power=1):
        n = marks[i]
        counts = Counter((0 if i == 0 else power * x[i-1]) % n for x in rs)
        if n == 5:
            if counts[1]:
                assert len({counts[j] for j in range(1, 5)}) == 1
            total = counts[0] - counts[1]
        else:
            total = Q(sum(counts[j]*c for j, c in enumerate(cos2[n])), 2)
        return n // gcd(n, power), 16 + total
    assert sum(n*n for n in marks) == 120
    print("Node   order   scaled overlap   proper powers")
    for i, name in enumerate(names):
        n, p = evaluate(i)
        assert (n, p) == (marks[i], overlaps[i])
        powers = {}
        for k in range(2, n):
            nk, pk = evaluate(i, k)
            if nk < n:
                powers[k] = names[list(zip(marks, overlaps)).index((nk, pk))]
        print(f"{name:>4} {n:7} {str(p):>16}   {powers}")
    assert evaluate(3, 2) == (2, 0) and evaluate(6, 2) == (2, 32)
    assert evaluate(5, 2) == (3, 13) and evaluate(5, 3) == (2, 32)


def graph_test():
    # Enumerate all rooted trees with these nine vertices and strictly
    # decreasing overlaps by choosing one higher parent for every nonroot.
    parents = [[j for j, q in enumerate(overlaps) if q > p] for p in overlaps[1:]]
    solutions = []
    tried = 0
    for choice in product(*parents):
        tried += 1
        sums = [0]*9
        for i, j in enumerate(choice, 1):
            sums[i] += marks[j]
            sums[j] += marks[i]
        if sums == [2*m for m in marks]:
            solutions.append({tuple(sorted((i, j))) for i, j in enumerate(choice, 1)})
    assert solutions == [set(edges)]
    assert len({frozenset(j if i == v else i for i, j in edges if v in (i, j))
                for v in range(9)}) == 9
    # Detailed balance of the graph transition law.
    for i, j in edges:
        assert Q(marks[i]**2, 120)*Q(marks[j], 2*marks[i]) == Q(marks[j]**2, 120)*Q(marks[i], 2*marks[j])
    print(tried, "decreasing trees,", len(solutions), "balanced solution")



def mckay_test():
    # Work in Z[phi] via a + b*phi and phi**2 = phi + 1.
    # The nine class sizes and spinor traces come from Evans and Pugh, Table 4.
    size = [1, 1, 12, 12, 12, 12, 30, 20, 20]
    spin = [(2, 0), (-2, 0), (0, 1), (-1, 1), (1, -1), (0, -1),
            (0, 0), (-1, 0), (1, 0)]
    other = [(a+b, -b) for a, b in spin]
    one = [(1, 0)] * 9

    def times(x, y):
        return [(a*c+b*d, a*d+b*c+b*d) for (a, b), (c, d) in zip(x, y)]

    def minus(x, y):
        return [(a-c, b-d) for (a, b), (c, d) in zip(x, y)]

    def pairing(x, y):
        terms = times(x, y)
        p, q = [sum(w*t[k] for w, t in zip(size, terms)) for k in (0, 1)]
        assert q == 0 and p % 120 == 0
        return p // 120

    # Symmetric powers through degree 5, then the mixed tensor, the other
    # spinor, and its symmetric square. Norm one certifies irreducibility.
    chars = [one, spin]
    for degree in range(2, 6):
        chars.append(minus(times(spin, chars[-1]), chars[-2]))
    chars.extend([times(spin, other), other, minus(times(other, other), one)])
    assert tuple(chi[0][0] for chi in chars) == marks
    transitions = {}
    for i, x in enumerate(chars):
        for j, y in enumerate(chars):
            assert pairing(x, y) == int(i == j)
            mult = pairing(times(spin, x), y)
            assert mult == int((min(i, j), max(i, j)) in edges)
            if mult:
                transitions[i, j] = Q(mult*marks[j], 2*marks[i])
        assert sum(p for (a, b), p in transitions.items() if a == i) == 1
    print("McKay probabilities from dimension 6:",
          [(marks[b], str(p)) for (a, b), p in transitions.items() if a == 5])


if __name__ == "__main__":
    twisted_test()
    for n in (2, 3, 4):
        glue(n)
    phase_test(roots())
    graph_test()
    mckay_test()
