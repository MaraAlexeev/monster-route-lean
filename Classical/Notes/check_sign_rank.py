# SPDX-License-Identifier: Apache-2.0
"""Rational checks for SignRank.md. Use Python 3.9+ with assertions on."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("This check requires assertions. Run without -O.")

N = 196883
A = F(13858, 3)
T = F(899)
lo, hi = F(-7, 3), F(155, 3)
sklo, skhi = F(-1, 3), F(845, 3)
mid = (lo + hi) / 2
rank_star = 96256
g_star = F(1, 564)
p_star = 92 * g_star
B2 = 92**2 * g_star
B_up = F("3.874")
small = F("0.016")
cut = F(1, 30)


def C(k):
    return (T - k) / A


def D(k):
    return (A - k) / N


def rank_at(k, g):
    """Rank giving equality in the corresponding side of (1)."""
    return (A / 2 - k) / (D(k) + C(k) * g)


# Eigenvalues from the symmetric and alternating fourth trace contractions.
assert all(k*k == F(148, 3)*k + F(1085, 9) for k in (lo, hi))
assert all(k*k == F(845, 3)*k - k/3 + F(845, 9) for k in (sklo, skhi))
assert hi - lo == 54 and skhi - sklo == 282
assert mid == F(74, 3) and (hi - mid)**2 == 729
assert A > T > hi > lo and N > 0
assert B2 == F(23, 12)**2 / F(47, 192)
assert 0 < cut**2 < g_star and B2 < B_up**2 < 16
assert rank_at(T, 0) == F(833208856, 11161) > 74000
assert rank_at(lo, 0) == F(492456, 5) < 98492
assert 97327 < rank_at(hi, 0) == F(18784302, 193) < 97328
assert rank_at(hi, cut**2) == F(952364111400, 9871063) > 96480

# Center the fourth trace. The cross trace has coefficients 992/3, -116, 40/3.
cross = 2*F(496, 3), -116, F(40, 3)
assert cross[0] == F(992, 3)
assert T - cross[0]/2 - lo == 736
assert T - cross[0]/2 - A/2 == -1576
assert -F(cross[1], 2) == 58
assert cross[2]/2 == F(20, 3)
assert 58*46 - 1576 == 1092
assert F(20, 3) - 58*46*g_star == 1092*g_star
assert 58*p_star == 1576*g_star + F(20, 3)

# (4) in the variables 1/r, 1, g, v, p, b, with the Ising equality test.
def phi(k, a):
    return (
        A/2 - k,
        -D(k)*(1-a)**2 - k*a*a,
        -C(k) - 2*a,
        -2*a,
        2*a*C(k),
        (1-C(k))*a*a,
    )


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


a, b = F(-5, 1344), F(1, 768)
star = (F(1, rank_star), 1, g_star, 0, p_star, B2)
for k, q in ((lo, a), (hi, b)):
    assert dot(phi(k, q), star) == 0
    # q minimizes the signed quadratic form at the sharp data.
    slope = g_star - D(k) - C(k)*p_star
    leading = (1-C(k))*B2 - D(k) - k
    assert slope == q*leading
    assert leading > 0 if k == lo else leading < 0

w = (A/2-lo)/(A/2-hi)
assert w == F(1156, 1129)
rank, constant, gcoef, vcoef, pcoef, bcoef = (
    x-w*y for x, y in zip(phi(lo, a), phi(hi, b))
)
assert rank == 0 and pcoef < 0 < bcoef
# Substitute the lower bound for p and upper bound for b, as in (5).
constant += pcoef*F(20, 3)/58 + bcoef*B2
gcoef += pcoef*1576/58
vcoef -= pcoef*736/58
assert gcoef == -F(420687, 8424598) and constant == -gcoef*g_star
assert vcoef == F(15217299, 438079096)
assert vcoef - gcoef*736/1092 == F(393489, 5753384) < F("0.07")

# (6) and its Cauchy bound.
lam = -a*C(lo)/(b*C(hi))
assert lam == F(27040, 8897)
assert a*C(lo) + lam*b*C(hi) == 0
assert lam**2 < 10*w and 10*(hi-lo) == 540
assert C(lo) + lam*C(hi) == F(216, 287) > F("0.75")
assert a + lam*b == F(135, 569408) and 0 < 8*(a+lam*b) < F("0.002")
assert F("0.75")*cut - F("0.002") == F("0.023")
assert 74000 * F("0.023")**2 > 540 * F("0.07")
print("The two spectral comparisons and the scalar-action threshold pass.")

# (7). For t in [small, cut], t^2 * poly(t) has no interior minimum.
c = C(mid)
def poly(t):
    return 1576*t*t + F(20, 3) - 58*B_up*t


def derivative_over_t(t):
    return 4*1576*t*t - 3*58*B_up*t + F(40, 3)


assert 0 < small < cut
assert derivative_over_t(small) > 0 > derivative_over_t(cut)
assert rank_at(hi, cut**2) > rank_star
for t in (small, cut):
    assert (c*rank_star*t)**2 * poly(t)/736 > 400
assert 729*(1-F(rank_star, N)) < 373 < 400

# Below small, poly(t) decreases and stays positive.
assert 2*1576*small < 58*B_up
assert c*rank_star*poly(small)/736 > 54
# z - 27(1-r/N) + crg = A/2-hi-rD(hi).
assert A/2-mid-27 == A/2-hi and D(mid)-F(27, N) == D(hi)
rank0 = rank_at(hi, 0)
assert A/2-hi == rank0*D(hi)
assert 27*(1-rank0/N) - c*rank0*small**2 > 0
assert 27**2 == 729 and 2*27 == 54
print("The small-mean estimates give 97328 <= r <= 98491 and t < 0.016.")

# Negative multiplicities on the two tensor squares.
def multiplicities(r, S):
    size = r*(N-r)
    minus = (-S - A*r/2 - sklo*size)/(skhi-sklo)
    plus = (-S + A*r/2 - T*r - lo*(size-r))/(hi-lo)
    assert 54*plus - 282*minus == 2*r*(N-r+1859)
    return minus, plus


assert A - T + lo == 2*1859
assert (N+1859) % 3 == 1
assert [r for r in range(3) if (2*r*(N-r+1859)) % 6 == 0] == [0, 1]
assert rank_star % 3 in (0, 1)
assert all(x.denominator == 1 for x in multiplicities(rank_star, rank_star**2*g_star))
allowed = [
    r for r in range(97328, 98492)
    if all(x.denominator == 1 for x in multiplicities(r, 0))
]
assert allowed == [97740, 98304]
print("Ranks surviving both integer tests at s = 0:", allowed)
