# SPDX-License-Identifier: Apache-2.0
"""Exact checks for BabyMoments.md, BabyLift.md and FourPeaks.md."""
from fractions import Fraction as F
from math import comb

n, m = 4371, 96255
N = 13571955000
lam = F(45, 7)
mu = F(3, 7)
a, b = F(88128, 49), F(28296, 49)
t, f, v = F(n+2, 3), 837, 31959


def crossing():
    # e distinguishes 1/2 from 1/16.
    assert (18-F(155, 16))*F(32, 7) == 38
    assert (F(23, 8)-F(57, 32))*F(32, 7) == 5
    assert 837*(837-38) == 153*n
    # Coefficients of J+T, S, I after the inserted trace subtraction.
    fourth = (166, -116, 52)
    fifth = (F(45, 2)+1-11+5, -11+2-F(7, 2), F(11, 2))
    assert [(y-F(x, 16))*F(8, 3) for x, y in zip(fourth, fifth)] == [19, -14, 6]
    d = 837-F(9, 47)
    special = 38-F(9, 47)
    dims = [n, 1139374, 356054375, 63532485]
    roots = [special, -19, -1, 6]
    for k, target in enumerate([n*m, 38*m, n*d*d]):
        assert sum(x*r**k for x, r in zip(dims, roots)) == target
    for i, r in enumerate(roots):
        j = d if i == 0 else F(0)
        s = (r**2-6+F(9, 47)*j)/5
        assert s*r + F(12, 47)*j == 19*(r+j)-14*s+6
        assert s-r-j/3 == (90 if r == -19 else 0)
    print("Crossing multiplicities", dims)


def apply_e(x):
    y, z = x
    return [279*y+153*z, F(2, 3)*y+38*z]


def apply_m(x):
    e = apply_e(x)
    ee = apply_e(e)
    tr = t*x[0]+f*x[1]
    vr = f*x[0]+v*x[1]
    out = []
    for i in range(2):
        tt = tr if i == 0 else 0
        vv = vr if i else 0
        cross = tr if i else vr
        q3 = (2*x[i]+3*tt)*F(1, 5)
        qu = (3*e[i]+cross)*F(1, 5)
        w = (vv+F(9, 2)*(3*ee[i]-38*e[i]-153*tt))*F(1, 10)
        out.append((540*q3+360*qu+260*w)/343)
    return out


def eigen(r):
    return (216+216*r+117*(3*r*r-38*r))/F(343)


def moments():
    assert t*v > f*f
    assert apply_m([1, 0]) == [a, b]
    assert apply_m([0, 1]) == [lam*a, lam*b]
    assert a*t+b*f == F(N, n)
    dims = [n, 63532485, 356054375, comb(n+2, 3)-2*n-63532485-356054375]
    evs = [a+lam*b, eigen(F(50, 3)), eigen(12), eigen(0)]
    assert evs == [F(1890216, 343), F(3888, 49), 0, F(216, 343)]
    assert sum(d for d, r in zip(dims, evs) if r > 0) == N
    assert sum(d*r for d, r in zip(dims, evs)) == N
    print("Sixth moment rank", N)

    # Projection of a peak cube to the two copies of X.
    proj = [a/(a*t+b*f), b/(a*t+b*f)]
    assert proj[0]*t+proj[1]*f == 1
    assert proj[0]*f+proj[1]*v == lam
    residual = []
    for total in (1, lam, (38*lam+153+2*lam**2)/3):
        residual.append(total-proj[0]-lam*proj[1])
        proj = apply_e(proj)
    assert residual[2] == F(50, 3)*residual[1]
    assert (1-residual[0])*N == n*evs[0]

    def kernel(d, y):
        small = (y-lam+residual[1])*d*F(3, 50)
        large = d**3-d*(1-residual[0])-small
        inner = d*(1-residual[0])/evs[0]+small/evs[1]+large/evs[3]
        assert inner == d*(F(343, 216)*d*d+F(17, 864)-F(245, 2592)*y)
        return inner

    assert kernel(F(1), lam) == 1
    labels = [0, 4, 5, 6, 8, 13, 32]
    differences = {i-j for i in labels for j in labels}
    rows = []
    for i in labels:
        for j in labels:
            if i < j or i+j < 8:
                continue
            d, y = F(i-j, 224), F(9*(i+j-8), 392)
            p = F(14, 3)*y-28*d*d-1
            if abs(p) == 1 or 224*p in differences:
                assert kernel(d, y) == 0
                rows.append((i, j))
    assert rows == [(4, 4), (8, 8), (13, 5), (32, 0)]
    print("Distinct peak pairs", rows)

    u, z = F(1, 49), F(1, 784)
    k = (a+b*lam-1-z*(F(N, n)-1))/(u*u-z*u)
    l = (F(N, n)-1-k*u)/z
    assert (k, l) == (3968055, 2370830336)
    assert N*(1+k*u**4+l*z**4) == F(2705813524440000, 117649)


def peaks():
    r, s, h = F(1, 8), F(7, 48), F(7, 64)
    assert r*r/4+s*s*lam+h == F(1, 4)
    assert r**3/2+F(4, 3)*s**3*lam**2+3*h*(r/2+s*lam) == F(1, 2)
    assert lam+1938*mu == 837
    assert -1+4*mu+F(14, 9)*mu*mu == 1
    assert -1+F(14, 3)*lam-28 == 1
    assert F(3, 2)*F(7, 30) == F(7, 20)
    # Traces for sums of orthogonal charge-7/10 vectors.
    for size in range(1, 6):
        c = F(7*size, 10)
        shift = 2*c/47
        norm = c/2-F(47, 4)*shift**2
        cubic = c-6*shift*norm-F(47, 2)*shift**3
        scalar = 3*shift/2
        assert 38*norm+n*scalar**2 == 19*c+17*c**2
        assert 5*cubic+3*scalar*38*norm+n*scalar**3 == 5*c+3*c**2+c**3
    assert 17*7**2 == 833 and 7**3 == 343
    assert 4*833-4*1939+n == -53
    assert 8*343-12*833+6*1939-n == 11
    for k in range(3, 8):
        charge = F(3, 2)-F(12, k*(k+2))
        assert 9/(2*charge) == (lam, F(9, 2), F(35, 9), F(18, 5), F(189, 55))[k-3]
        for i in (0, 1):
            a0 = (1+(2*i-1)*F(3, k+1))/2
            b0 = (2-a0)/3
            assert a0*(1-a0) == 2*charge*b0*(1-b0)/3 == 4*charge/(27-2*charge)
            assert a0/2+charge*b0 == 1-F(6, (k+i)*(k+i+1))
    slack = 4*F(26, 5)/lam-1-F(2, 5)-F(6, 7)
    assert slack > 0 and slack**2 > F(32, 35)
    assert lam*F(32, 35)**2 > F(26, 5)
    print("Peak, sign and charge checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    crossing()
    moments()
    peaks()
