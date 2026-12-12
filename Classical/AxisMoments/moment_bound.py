# SPDX-License-Identifier: Apache-2.0
"""Bounds for MomentBound.md. Fraction arithmetic, without sphere integration."""
from fractions import Fraction as Q
from math import factorial

p = 25000000
n = 196882
r = Q(14, 100)


def exp_lower(x, k=30):
    assert x >= 0
    return sum(Q(x)**j / factorial(j) for j in range(k+1))


def square_peak(c):
    return 4*(1-c/12)**2/((c/2)*(1-c/24))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    peak = square_peak(Q(1, 2))
    assert peak == Q(23, 12)**2/Q(47, 192)
    assert square_peak(Q(7, 10)) < Q(85, 100)**2*peak
    assert Q(13858, 3)/peak < 308
    c = Q(".99")
    g = Q(".966")
    grad = Q(".683")
    ratio = Q("3.22")
    a = Q(".24")
    assert 1-r*r > c*c
    assert c**3 - Q(".066")*r*r - r**3 > g
    assert 3*r + 3*a*r**3/c + 6*a*r + 3*r*r < grad
    assert 3/g + r*grad/g**2 < ratio
    for upper, k in [(a, Q("1.39")), (Q(".022"), Q("2.70"))]:
        lower = 3*c - 3*r*r/c - 6*upper - 3*a*(5*r*r/c + r**4/c**3)
        assert lower - Q(2, p) > k
    assert 6*r == Q(".84")
    print("Peak and local derivative bounds passed")

    k = Q("1.39")
    weight = 616*(4371/k**2+(n-4371)/Q("2.70")**2)
    assert weight < 17700000
    assert Q(".84")/k < Q(".61")
    assert 4*r*ratio/Q(".84") < Q("2.2")
    # Bound .39^(-1.2) by raising the target to the fifth power.
    cut = 1 + Q(".61")*Q("1.2") + Q("1.4")*Q(".61")**2*Q("2.2")*Q("1.2")
    assert Q(".39")**-6 < cut**5
    assert 17700000*ratio**2*Q("1.4")/(k*p) < Q("7.4")
    print("Variance interpolation constants passed")

    h = lambda s: s*s*(Q(".78")-s-Q(".4")*s*s)
    end = Q(".4")
    assert (1-end**2)*(1-end**2+Q(".72")*end**2)**2 < (Q(".95")-end**3)**2
    # Uniform lower bound on the inner denominator, and a Taylor majorant.
    assert Q("1.57")/(1-Q("1.57")*Q(".05")**2) < Q("1.6")
    assert p*Q("1.6")*Q(".05")**2 == 100000
    # (1-1.5s²+.4s⁴)² - (1-s²)³ = s⁴(.05-.2s²+.16s⁴).
    assert Q(".05")-Q(".2")*end**2 > 0
    for s in [r, end]:
        assert s*s*(Q("1.56")-3*s-Q("1.6")*s*s) > Q(n,p)
    assert h(r) > Q(".632")*r*r
    assert exp_lower(16) > 2*n/r and exp_lower(Q("1.0297")) > Q("2.8")
    assert 16+n*Q("1.0297")+100000-Q(".632")*p*r*r < -6900
    assert exp_lower(3) > 20 and exp_lower(14) > 2*(n+1)
    assert 14+3*n+100000-Q(".05")*p < 0
    # Sum a geometric bound for the exponential tail after the 50th term.
    x = Q('7.4')
    upper_exp = exp_lower(x,50) + x**51/factorial(51)/(1-x/52)
    assert upper_exp < 1636
    cap = 7199743533955426
    moon = 97239461142009186000
    assert Q(1+2*cap*1637,2*moon) < Q(".122") < Q(1,8)
    print("Tail bounds and final ratio passed")


if __name__ == "__main__":
    main()
