"""Arithmetic checks for the 12 December 2026 literature survey. Python 3.9+.

Run with assertions enabled. No external packages or network needed.
"""
from fractions import Fraction as F
from math import ceil, comb


def coefficient(flavors, sign, degree=24):
    """Coefficient at degree for product of (1 + sign*x^k)^flavors(k)."""
    c = [1] + [0]*degree
    for k in range(1, degree + 1):
        m = flavors(k)
        c = [sum(c[i-k*j] * comb(m, j) * sign**j
                 for j in range(i//k+1)) for i in range(degree+1)]
    return c[degree]


def recurrence(flavors, sign, degree=24):
    """Second computation using x times the logarithmic derivative."""
    b = [0]*(degree+1)
    for k in range(1, degree+1):
        for j in range(1, degree//k+1):
            b[k*j] -= k * flavors(k) * (-sign)**j
    c = [1]
    for i in range(1, degree+1):
        total = sum(b[j]*c[i-j] for j in range(1, i+1))
        assert total % i == 0
        c.append(total//i)
    return c[degree]


def paired_counts(flavors):
    result = []
    for sign in (1, -1):
        d = coefficient(flavors, sign)
        assert d == recurrence(flavors, sign)
        result.append(d)
    assert abs(result[1]) <= result[0]
    return tuple(result)


def neutral():
    print("Order | ordinary coefficient | signed coefficient")
    for p in (2, 3, 5, 7, 13):
        def slots(k):
            return 576//(p-1) if k % p else 0
        ordinary, signed = paired_counts(slots)
        assert (ordinary == signed) == (p == 2)
        print(p, ordinary, signed)
    # Construct phase multiplicities from cycles, then check the eta quotient.
    for p in (3, 5, 7, 11, 23):
        n, a = 2*p, 24//(p+1)
        mult = [0]*n
        for d in (1, p):
            for j in range(d):
                mult[(2*j+1)*(p//d)] += a
        assert sum(mult) == 24 and not mult[0]
        h = sum(F(j*(n-j)*c, 4*n**2) for j, c in enumerate(mult))
        assert h == 1 + F(1, n)
        # Both exponent sequences are n-periodic. Check one full period.
        def eta_slots(k):
            return 24*a*(1 + (k % p == 0) - (k % 2 == 0) - (k % n == 0))
        assert a*(1+p) == 24
        assert all(eta_slots(k) == 24*mult[k % n] for k in range(1, n+1))
        ordinary, signed = paired_counts(eta_slots)
        assert ordinary == signed > 0
        print(n, "(Mathieu)", ordinary, signed, "unnegated fixed dimension", 2*a)
    upper, _ = paired_counts(lambda k: 288 if k == 1 else 576)
    lower = comb(576, 24)
    assert lower > 783312 * upper
    print("Upper bound, order > 2", upper)
    print("Lower bound, inversion", lower)


def potts():
    # The eta quotient q H: only (1-q)^12 and (1-q^2)^12 matter here.
    H = [1, -12, comb(12, 2) - 12]
    assert H == [1, -12, 54] and H[2] + 3**6 == 783
    # energy, full multiplicity, trace of g on that eigenspace
    spectrum = [(0, 57478, 57478), (F(1, 15), 129168, -64584),
                (F(2, 5), 8671, 8671), (F(2, 3), 1566, -783), (2, 1, 1)]
    assert sum(m for h, m, t in spectrum) == 196884
    chi = sum(t for h, m, t in spectrum)
    assert chi == 783
    fixed = (196884 + 2*chi)//3
    assert fixed == 66150
    # u = p - omega/30, so L_u = L_p - I/15 on weight two.
    tr = sum((h-F(1, 15))*t for h, m, t in spectrum)
    tr_fixed = sum((h-F(1, 15))*F(m+2*t, 3) for h, m, t in spectrum)
    norm = F(2, 5)-F(12, 30**2)
    assert norm == F(29, 75)
    assert tr == -3645*norm and tr_fixed == -2430*norm
    assert F(3, 5)*(-tr/(3*729)) == norm
    positive_lower = 9720*(F(2, 5) - F(1, 15))
    negative_upper = 8*F(4620, 57477) - 9720*F(2, 3)
    assert positive_lower > 0 > negative_upper
    print("Potts curvature bounds", positive_lower, negative_upper)
    print("Potts, fixed dimension, trace, fixed trace, squared norm", fixed, tr, tr_fixed, norm)


def genus():
    # Farkas-Popa, Theorem 1.1, at a=12 and b_0 >= 2.
    bounds = {1: 12*2 - 12}
    for i in range(2, 11):
        bounds[i] = (6*i+18)*2 - (i+1)*12
    exceptional = F(78*1155*2 - 11*1170*12, 1262)
    bounds[10] = min(bounds[10], ceil(exceptional))
    assert bounds == {1: 12, **{i: 24 for i in range(2, 10)}, 10: 21}
    print("Exceptional bound", exceptional, "separating orders", bounds)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions (do not use -O).")
    potts()
    neutral()
    genus()
