"""Checks for the circle and the two lattice descriptions. Python 3.9+, no packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod


def casimir(n, counts):
    return sum(c * (1 - F(6*j*(n-j), n*n)) for j, c in counts.items())


def shift(n):
    # Integral vector of E8 with a root pairing to one.
    for tail in combinations_with_replacement(range(isqrt(2*n)+1), 6):
        x = (0, 1) + tail
        if sum(t*t for t in x) == 2*n and sum(x) % 2 == 0:
            return x
    raise ValueError(n)


def shell(n, v, a):
    """Count E8 vectors r with |r + av/n|^2/2 <= 1.
    y = 2r has common parity, sum y divisible by 4. Recurse on the
    remaining squared distance budget for |n y + 2av|^2.
    """
    result = Counter()

    def rec(i, parity, left, total, dot):
        if i == 8:
            if total % 4 == 0:
                assert dot % 2 == 0
                j = (dot//2 + a) % n
                h = 1 - F(left, 8*n*n)
                assert (h - F(a*j, n)).denominator == 1
                result[j, h] += 1
            return
        off = 2*a*v[i]
        lim = isqrt(left)
        lo = -((lim+off)//n)
        hi = (lim-off)//n
        for y in range(lo+(parity-lo) % 2, hi+1, 2):
            rec(i+1, parity, left-(n*y+off)**2, total+y, dot+y*v[i])
    for parity in (0, 1):
        rec(0, parity, 8*n*n, 0, 0)
    return result


def lattice(n):
    # Shift in one E8 of E8^3. Other factors supply 496 currents.
    v = shift(n)
    data = [shell(n, v, a) for a in range(n)]
    assert data[0][0, 0] == 1
    assert all(not any(h == 0 for j, h in t) for t in data[1:])
    weights = Counter({(a, j): t[j, 1] for a, t in enumerate(data) for j in range(n)})
    weights[0, 0] += 8 + 496
    c = {j: weights[0, j] for j in range(n)}
    b = {a: weights[a, 0] for a in range(n)}
    assert sum(c.values()) == sum(b.values()) == 744
    off = sum(k for (a, j), k in weights.items() if a and j)
    # Every generator. W'(a,j) = W(u*a,u^{-1}*j).
    tests = 0
    for u in range(1, n):
        if gcd(u, n) != 1:
            continue
        inv = pow(u, -1, n)
        p = casimir(n, {j: c[inv*j % n] for j in range(n)})
        pp = casimir(n, {a: b[u*a % n] for a in range(n)})
        s = ss = 0
        for a in range(1, n):
            for d in range(1, (n-1)//a + 1):
                k = data[u*a % n][-inv*d % n, 1-F(a*d, n)]
                s += d*k
                ss += a*k
        assert sum(b.values()) == 24 + n*p - 24*s
        assert sum(c.values()) == 24 + n*pp - 24*ss
        tests += 2
    return tests, off


def checks():
    for n in (2, 3, 5, 7, 13, 6):
        c = {j: 24//(n-1) for j in range(1, n)} if n != 6 else {1: 12, 5: 12}
        h = sum(mult * F(j*(n-j), 4*n*n) for j, mult in c.items())
        p = casimir(n, c)
        m = n*(h-1)
        assert m == (1 if n != 6 else -1)
        assert n*p == -24*m
        print(f"order {n:2}    h = {str(h):>5}    m = {m}    P = {p}")
    tests = off = 0
    for n in range(2, 25):
        k, a = lattice(n)
        if n in (4, 6, 12, 24):
            print(f"E8 shift {n:2}    off-axis weight-one states = {a}")
        tests += k
        off += a
    assert off > 0
    print(f"{tests} directed E8^3 identities checked at orders 2 through 24")

    def plane(d):
        return {(a, b) for a in range(6) for b in range(6)
                if a % d == b % (6//d) == 0}
    assert {(b, a) for a, b in plane(3)} == plane(2)
    assert all(a*b % 6 == 0 for a, b in plane(3) | plane(2))
    assert {b for a, b in plane(2) if a == 0} == {0, 3}
    assert all((-1)**(a//3) == (-1)**a for a, b in plane(3))
    assert 448345497600 % 25 == 0 and prod(3**6-3**k for k in range(6)) % 25 != 0
    print("Order-six labels and Suzuki divisibility checked")


if __name__ == "__main__":
    checks()
