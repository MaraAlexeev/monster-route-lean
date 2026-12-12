# SPDX-License-Identifier: Apache-2.0
"""Exact finite calculations for TriangleAlgebra.md, using the standard library."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def gap(m):
    """One minus the central charge."""
    return Q(6, m * (m + 1))


def value_squared(m):
    r = gap(m)
    return 16 * r**2 / (1 - r**2)


def rational_square(q):
    return (q >= 0 and isqrt(q.numerator)**2 == q.numerator
            and isqrt(q.denominator)**2 == q.denominator)


def weights(m):
    return {Q(((m + 1)*i - m*j)**2 - 1, 4*m*(m + 1))
            for i in range(1, m) for j in range(1, m + 1)}


def kacs():
    assert [1 - gap(i) for i in range(3, 6)] == [Q(1, 2), Q(7, 10), Q(4, 5)]
    assert value_squared(5) == Q(2, 3)
    cases = {(h, (4 - 5*h)/2) for h in weights(5) if Q(2, 5) <= h <= 1}
    assert cases == {(Q(2, 5), 1), (Q(21, 40), Q(11, 16)), (Q(2, 3), Q(1, 3))}
    print("Tangent weights:", ", ".join(str(h) for h, _ in sorted(cases)))


def null_vector():
    h, c = Q(2, 3), Q(4, 5)
    a, b = -Q(10, 3), Q(10, 9)
    # The L_1 coefficients on L_{-1}^2 and L_{-2}, then L_2 on L_{-1}.
    assert 6*(h + 1) + 3*a == 0
    assert 2*h*a + 4*b == 0
    assert 18*h + 6 + a*(4*(h + 1) + c/2) + 5*b == 0

    def channel(k):
        # Apply the matrix coefficient recursion from the outer mode inwards.
        def descend(*word):
            if not word:
                return Q(1)
            n, rest = word[0], word[1:]
            return (-1)**n * (h + sum(rest) + n*h - k) * descend(*rest)
        return descend(1, 1, 1) + a*descend(2, 1) + b*descend(3)

    # Equality of polynomials of degree at most three, checked at four points.
    for k in map(Q, range(4)):
        assert channel(k) == k*(k - h)*(k - 3)
    assert channel(Q(21, 40)) != 0
    print("Level-three null vector and forbidden product checked")


def strict_case(b, lower, nonsquares, last_value, last_test):
    t2 = value_squared(5)
    assert lower == t2 * 4*b**3 / (1 + 3*b)
    # The m=5 value is t^2. Subsequent values decrease strictly.
    m = 6
    actual = []
    while value_squared(m) >= lower:
        r = gap(m)
        h_gap2 = r*r + (1 - r*r)*b*(1 + b)/6
        assert not rational_square(h_gap2)
        actual.append(h_gap2)
        m += 1
    assert actual == nonsquares
    assert value_squared(m) < lower <= value_squared(m - 1)

    # For m'=5 the negative root has u=-s, v>0.
    s = b/(1 + b)
    assert b/s - (1 + b)*s == 1
    first_ratio2 = s*s/(1 - s*s)  # (u/v)^2
    second_ratio2 = (b/(1 + 2*b))**2 / first_ratio2
    u2 = second_ratio2/(1 + second_ratio2)
    assert u2 == 1/(2 + 2*b)
    t_last2 = t2 * (b - (1 + b)*u2)**2 / u2
    assert t_last2 == last_value == t2*(2*b - 1)**2*(1 + b)/2 > 0
    test = 36*(16 + t_last2)/t_last2
    assert test == last_test and not (test.denominator == 1 and rational_square(test))
    print(f"b={b} excluded, m' from 5 to {m-1}, final test {test}")


def triangle():
    # Basis a, Y=sqrt(6)y, X=sqrt(6)x. The Gram matrix is diag(1,6,6).
    def product(v, w):
        a, b, c = v
        d, e, f = w
        return (2*a*d + 12*(b*e + c*f),
                2*(a*e + b*d + b*e - c*f),
                2*(a*f + c*d - b*f - c*e))

    def gram(v, w):
        return v[0]*w[0] + 6*(v[1]*w[1] + v[2]*w[2])

    a = (1, 0, 0)
    r, i = (0, Q(1, 2), 0), (0, 0, Q(1, 2))  # z=r+i sqrt(-1)
    rr, ii, ri = product(r, r), product(i, i), product(r, i)
    assert gram(r, r) == gram(i, i) == Q(3, 2) and gram(r, i) == 0
    for j in range(3):
        assert rr[j] - ii[j] == 2*r[j] and ri[j] == -i[j]
        assert rr[j] + ii[j] == 6*a[j]
    p = (Q(2, 5), Q(1, 5), 0)
    assert product(p, p) == tuple(2*x for x in p)
    assert 2*gram(p, p) == Q(4, 5)
    # The numerator in the Schur complement has degree at most two.
    for lam in map(Q, range(3)):
        assert (1 - lam)**2 - (lam - 2)**2 == 2*lam - 3
    print("Triangle, Potts vector and overlap coefficient checked")


if __name__ == "__main__":
    kacs()
    null_vector()
    strict_case(Q(1, 3), Q(4, 81),
                [Q(41, 441), Q(1793, 21168), Q(313, 3888), Q(19, 243)],
                Q(4, 81), Q(11700))
    strict_case(Q(11, 16), Q(1331, 4704), [Q(47, 224)],
                Q(81, 1024), Q(65860, 9))
    triangle()
