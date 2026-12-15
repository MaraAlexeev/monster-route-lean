# SPDX-License-Identifier: Apache-2.0
"""Finite checks for FourStates.md. Standard library, exact fractions."""
from fractions import Fraction as Q


def r(m):
    return Q(6, m*(m+1))


def squared(m):
    return 16*r(m)**2/(1-r(m)**2)


def labels(m):
    return {Q(((m+1)*i-m*j)**2-1, 4*m*(m+1))
            for i in range(1, m) for j in range(1, i+1)}


def pairs(m):
    c = 1-r(m)
    return {(h, (c-h)/(2*r(m))) for h in labels(m) if 3*c-2 <= h <= 1}


def check_circle(m, b):
    # Negative root: bounds on the new index, then its tangent energy.
    t2 = squared(m)
    lower = 4*t2*b**3/(1+3*b)
    n = m+1
    while squared(n) >= lower:
        gap2 = r(n)**2 + (1-r(n)**2)*b*(1+b)*t2/4
        assert not any((1-h)**2 == gap2 for h in labels(n) if h < 1)
        n += 1
    s = b/(1+b)
    assert b/s-(1+b)*s == 1
    ratio2 = b**2/(1+2*b)**2*(1-s*s)/(s*s)
    u2 = ratio2/(1+ratio2)
    assert u2 == 1/(2+2*b)
    # Positive root. Use the absolute critical value on the line.
    val2 = t2*((1+b)*u2-b)**2/u2
    assert val2 == t2*(2*b-1)**2*(1+b)/2 > 0
    m2 = m
    while squared(m2+1) >= val2:
        m2 += 1
    assert squared(m2+1) < val2 < squared(m2)
    print(m,b,"index <=", n-1, "other squared value",val2,"between indices",m2,m2+1)


def N(t):
    return t*(7*t*t+24*t-24)/7


def allowed(m):
    return (1/r(m)**2-1)/3


def other(t):
    return 8*(1-t)/(7*t+8)


def check_roots(m, low, hi, n):
    a, b = Q(low,10000), Q(hi,10000)
    assert -Q(8,7) < a < b < 0
    assert N(b) < allowed(m) < N(a)
    assert 1 < other(b) < other(a)
    assert allowed(n) < N(other(b)) < N(other(a)) < allowed(n+1)
    print("Index",m,"forces other between",n,n+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert pairs(3)=={(0,Q(1,2)),(Q(1,2),0),(Q(1,16),Q(7,16))}
    assert pairs(4)=={(Q(1,10),1),(Q(7,16),Q(7,16)),(Q(3,5),Q(1,6))}
    assert pairs(7)=={(Q(3,4),Q(2,3))}
    assert pairs(8)=={(Q(7,9),Q(5,6))}
    assert pairs(9)=={(Q(4,5),1)}
    for m in (4,7,8):
        for h,b in sorted(pairs(m)):
            if b < 1:
                check_circle(m,b)
    assert allowed(4) < N(Q(-8,7)) < allowed(5)
    check_roots(3,-2387,-2386,4)
    check_roots(4,-6452,-6451,9)
