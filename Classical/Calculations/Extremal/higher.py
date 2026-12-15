# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic for Higher.md. Run python3 -B higher.py (stdlib only)."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, prod

D = 196883


def binomial(n, k):
    return F(prod(n-i for i in range(k)), factorial(k))


def polynomial(r, t, s=0):
    return binomial(1+t+2*r, 2*r) + binomial(1+s-t+2*r, 2*r)


def solve(a, b):
    n = len(a)
    w = [list(map(F, row)) + [F(value)] for row, value in zip(a, b)]
    for i in range(n):
        den = w[i][i]
        assert den
        w[i] = [x/den for x in w[i]]
        for j in range(n):
            if i != j:
                w[j] = [u-w[j][i]*v for u, v in zip(w[j], w[i])]
    return [row[-1] for row in w]


def partitions(n, minpart=2, cap=None):
    if n == 0:
        yield ()
    for i in range(minpart, (n if cap is None else min(n, cap))+1):
        for rest in partitions(n-i, minpart, i):
            yield (i,) + rest


@lru_cache(None)
def expectation(seq, h=0):
    """Virasoro highest-weight expectation at c=24 via the first adjacent inversion."""
    if not seq:
        return 1
    if seq[0] < 0 or seq[-1] > 0:
        return 0
    if seq[0] == 0:
        return h*expectation(seq[1:], h)
    if seq[-1] == 0:
        return h*expectation(seq[:-1], h)
    i = next(k for k in range(len(seq)-1) if seq[k] > seq[k+1])
    a, b = seq[i:i+2]

    def contraction(*modes):
        return expectation(seq[:i] + modes + seq[i+2:], h)

    return (contraction(b, a) + (a-b)*contraction(a+b)
            + int(a == -b)*2*(a**3-a)*contraction())


def ward(n, h=0):
    basis = list(partitions(n-h, 1 if h else 2))
    gram = [[expectation(p[::-1]+tuple(-i for i in q), h) for q in basis]
            for p in basis]
    rhs = [prod(h+sum(p[i:])+k-2 for i, k in enumerate(p)) for p in basis]
    coeff = solve(gram, rhs)
    vac = sum(x*y for x, y in zip(coeff, rhs))
    return vac, list(zip(coeff, basis))


def grade(n):
    vac, terms = ward(n)
    raw = F(D, 3) + (n-3)*F(13859, 3) + comb(n-1, 3) + int(n == 4)
    residual = raw - D*vac
    assert residual == (F(20620704, 878199601) if n == 12 else 0)

    def at(h):
        return D*sum(c*prod((k-1)*h + sum(p[i+1:]) for i, k in enumerate(p))
                     for c, p in terms)

    return at


def primary_count():
    """Compute J from E4^3 / Delta - 744 and remove Virasoro descendants."""
    def product(a, b):
        return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(7)]

    e4 = [1] + [240*sum(i**3 for i in range(1, n+1) if n % i == 0) for n in range(1, 7)]
    v = product(product(e4, e4), e4)
    for n in range(1, 7):
        v = product(v, [comb(k//n+23, 23) if k % n == 0 else 0 for k in range(7)])
    v[1] -= 744
    p = []
    for n in range(7):
        p.append(v[n] - sum(x*len(list(partitions(n-i, 2 if i == 0 else 1)))
                             for i, x in enumerate(p)))
    return p


def main():
    basis = [[polynomial(r, t) for r in range(4)] for t in range(4)]
    a = solve(basis, [polynomial(4, t) for t in range(4)])
    print("subtracted coefficients for lambda_4,...,lambda_10:", *a)
    for t in range(9):
        diff = polynomial(4, t) - sum(u*polynomial(r, t) for r, u in enumerate(a))
        assert diff == F(t, 4)*comb(t+3, 7)
    for h in range(2, 7):
        for s in range(1, h+1):
            nodes = list(range((s+1)//2, h-1))
            if h == 2:
                nodes.append(2)
            assert len(nodes) <= 4
            solve([[polynomial(r, t, s) for t in nodes] for r in range(len(nodes))],
                  [1]*len(nodes))
    for n in range(2, 7):
        for h in (0, *range(2, n+1)):
            ward(n, h)  # Nonzero pivots for all descendant counts.
    vac = [grade(4+2*r) for r in range(5)]
    for s in [1, 2]:
        b = solve([[polynomial(r, t, s) for r in range(4)] for t in range(1, 5)],
                  [polynomial(4, t, s) for t in range(1, 5)])
        assert polynomial(4, 5, s) - sum(y*polynomial(r, 5, s) for r, y in enumerate(b)) == 3-s
    assert solve([[3, 22], [32, 30]], [11, 22]) == [F(77, 307), F(143, 307)]
    assert ward(5, 3)[0] == F(283, 141)
    assert ward(7, 3)[0] == F(428, 141)
    assert ward(7, 5)[0] == F(1349, 307)
    for q in [0, 282]:
        b5 = 4*q + 4 - 2*q*ward(5, 3)[0]
        b7 = 6*q + 20 - 2*q*ward(7, 3)[0] - b5*ward(7, 5)[0]
        assert b5 == (0 if q else 4)
        assert b7 == (0 if q else F(744, 307))
    print("Weight 7 lowering and skew Gram checks passed")

    def constant(h):
        return sum(c*(f(h) - F(D*h, 6)) for c, f in zip(a+[-1], vac))

    values = [constant(h) for h in range(7)]
    print("constant term c(0),...,c(6):", *values)
    print("Newton coefficients:", end=" ")
    while values:
        print(values[0], end=" ")
        values = [y-x for x, y in zip(values, values[1:])]
    print()
    p = primary_count()
    print("primary dimensions 0,...,6:", *p)
    rank = D*(D+1)//2 - 1 - D - p[4]
    assert 0 < rank < p[6]
    assert D*(D-1)//2-p[3] == p[5]
    A = F(13858, 3)
    assert D*A/2 + F(7, 3)*D*(D+1)/2 - F(8, 41)*D*A - F(5, 213)*D == 54*p[4]
    assert -D*A/2 + F(1, 3)*D*(D-1)/2 == 282*p[3]
    print("weight 6 eigenvalues (multiplicity):", constant(6), p[6]-rank,
          constant(6)+4, rank)
    # At h=2 the vacuum intermediate appears at t=2, killed by interpolation.
    assert constant(2) == F(20620704, 878199601)
    print("Arithmetic checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    main()
