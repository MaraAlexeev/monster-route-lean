# SPDX-License-Identifier: Apache-2.0
"""Exact finite calculation for TriangleSpectra.md. Python 3, standard library only."""
from fractions import Fraction as Q
from math import comb

D = 196884
P = Q(2, 5)
J = Q(1, 15)
K = Q(2, 3)


def reduced(matrix):
    a = [list(map(Q, row)) for row in matrix]
    pos = 0
    for col in range(len(a[0]) - 1):
        pivot = next((i for i in range(pos, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[pos], a[pivot] = a[pivot], a[pos]
        lead = a[pos][col]
        a[pos] = [x / lead for x in a[pos]]
        for i, row in enumerate(a):
            if i != pos and row[col]:
                a[i] = [x - row[col] * y for x, y in zip(row, a[pos])]
        pos += 1
    assert all(not any(row) for row in a[pos:]), "inconsistent system"
    return a[:pos]


def traces(t):
    # Matsuo, Corollary 4.1, repeated argument p + t a.
    b, c, d, e, f = (2**max(r-2,0) * (P*(1+t)**r + (1-P)*t**r)
                     for r in range(1, 6))
    return [D, 32814*b, 4620*c + 5084*b*b,
            900*d + 1860*b*c + 744*b**3,
            216*e + 456*b*d + 156*c*c + 480*c*b*b + 104*b**4,
            60*f + 130*b*e + 80*c*d + 140*d*b*b
            + 90*c*c*b + 100*c*b**3 + 14*b**5]


def moments():
    result = {}
    for degree in range(6):
        eq = [[comb(degree, v)*t**v for v in range(degree+1)]
              + [traces(t)[degree]] for t in range(degree+1)]
        for v, row in enumerate(reduced(eq)):
            result[degree-v, v] = row[-1]
    return result


def single_axis(moment):
    labels = [0, J, P, K, Q(1, 40), Q(5, 40), Q(21, 40), Q(7, 5), Q(65, 40)]
    eq = [[x**u for x in labels] + [moment[u, 0] - 2**u] for u in range(6)]
    odd = [0, 0, 0, 0, 1, 1, 1, 0, 1]
    counts = {}
    for negative in (0, 96256):
        rows = reduced(eq + [odd + [negative]])
        assert all(r[:7] == [int(i == j) for j in range(7)] for i, r in enumerate(rows))
        a, b, c = rows[3][-3:]
        assert a > 0 and b > 0
        if negative:
            assert (4*a, 4*b, 4*c) == (990, 2427, 5559)
        sol = []
        for x in range(int(c // a) + 1):
            for y in range(int(c // b) + 1):
                n = [r[-1]-r[-3]*x-r[-2]*y for r in rows] + [Q(x), Q(y)]
                if min(n) >= 0 and all(t.denominator == 1 for t in n):
                    sol.append(list(map(int, n)))
        assert len(sol) == 1
        counts[negative] = sol[0]
        print("Odd dimension", negative, "counts off p", sol[0])
    assert counts[0] == [57478,129168,8671,1566,0,0,0,0,0]
    assert counts[96256] == [31672,64584,3588,783,66079,26588,3588,0,1]
    # Remove the two other directions in the plane.
    return {s: {x: n - int(x in (0,P)) for x,n in zip(labels,counts[s])
                if x != Q(7,5)} for s in counts}


def blocks():
    # For each h give the aggregate label counts of three axes per state.
    for h in (Q(0), Q(1,2), Q(1)):
        yield h, {0: 3-3*h, P: 3*h}
    for h in (Q(1,6), K, Q(11,12), Q(5,3)):
        m = 2*h-Q(1,3)
        yield h, {J: 3-m, K: m}
    for h, m, n in [(Q(1,9),0,0), (Q(4,9),1,0), (Q(7,9),Q(1,2),1)]:
        yield h, {0: 1-m, P: m, J: 2-n, K: n}
    for s in [(1,), (5,), (21,), (1,5), (1,21), (1,5,21), (1,21,65)]:
        yield Q(sum(s),16*len(s)), {Q(i,40): Q(3,len(s)) for i in s}


def system(moment, counts, columns):
    for h, w in columns:
        assert sum(w.values()) == 3
        assert sum(x*y for x,y in w.items()) == Q(6,5)*h
    eq = [[w.get(x,0) for h,w in columns] + [3*n] for x,n in counts.items()]
    for (u,v), total in sorted(moment.items()):
        if u == 1 or (u and not v):
            continue
        rhs = 3*(total - 2**v*(0**u + P**u + 2**u))
        row = [h**v*sum(x**u*y for x,y in w.items()) for h,w in columns]
        eq.append(row + [rhs])
    return reduced(eq)


def main():
    moment = moments()
    counts = single_axis(moment)
    columns = list(blocks())
    assert len(columns) == 17
    rows = system(moment, counts[96256], columns)
    target = [int(h == Q(11,12)) for h,w in columns]
    assert len(rows) == 16 and target + [-90] in rows
    print("Odd case: rank 16, forced dimension at h=11/12 is -90")
    rows = system(moment, counts[0], columns[:10])
    dims = [16753, 5632, 22, 41472, 1782, 0, 0, 112266, 16038, 2916]
    assert rows == [[int(i == j) for j in range(10)] + [n] for i,n in enumerate(dims)]
    assert sum(dims) + 3 == D
    joint = sum(dims[:3]) + 3
    single = counts[0][0] + counts[0][P] + 3
    assert (single,joint) == (66150,22410)
    print("Even case: rank 10, common fixed dimension", joint)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
