# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic for Counterexample.md. Python standard library only.
The quadratic number u satisfies u^2 = b^2 + 4 n A/(m-2).
Each Gram entry depends only on the intersection size. Test every size.
"""
from fractions import Fraction as Q
from math import comb, isqrt


n, b, A = Q(47,192), Q(23,12), Q(13858,3)


class Radical:
    # a+b*sqrt(delta) in the active quadratic field
    delta = None

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, y):
        if not isinstance(y,Radical):
            y = Radical(y)
        return Radical(self.a+y.a, self.b+y.b)

    __radd__ = __add__

    def __neg__(self):
        return Radical(-self.a,-self.b)

    def __sub__(self,y):
        return self + (-y)

    def __rsub__(self,y):
        return (-self) + y

    def __mul__(self,y):
        if not isinstance(y,Radical):
            y = Radical(y)
        return Radical(self.a*y.a+self.b*y.b*self.delta,
                       self.a*y.b+self.b*y.a)

    __rmul__ = __mul__

    def __eq__(self,y):
        diff = self-y
        return diff.a == diff.b == 0

    def positive(self):
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        return (self.a*self.a-self.b*self.b*self.delta)*self.a > 0


def falling(x,k):
    value = 1
    for j in range(k):
        value *= x-j
    return value


def test(m,K):
    d = m-1
    metric = Q(m-2,m)/A
    Radical.delta = b*b+4*n*A/(m-2)
    u = Radical(0,1)
    assert isqrt(Radical.delta.numerator*Radical.delta.denominator)**2 != (
        Radical.delta.numerator*Radical.delta.denominator)
    low, high = (b-u)*Q(1,2), (b+u)*Q(1,2)
    t = Q(m,2)*(1-b*u*(1/Radical.delta))
    count_product = m*m*n*A/(4*n*A+b*b*(m-2))
    assert count_product.denominator != 1
    assert t*(m-t)==count_product
    assert (t-(2*K-1)).positive() and (m-2*t).positive()
    assert m*low+u*t==0
    for r in (low, high):
        assert r*r==b*r+n/(m*metric)
    assert Q(m-2,m)/metric==A
    assert Q(m-3,m)/metric!=899
    if m==196884:
        assert 2*m == 32814*12 and 4*m==4620*12+5084*144

    def moment(j):
        return falling(t,j)*Q(1,falling(m,j))

    for j in range(2*K):
        assert j*moment(j)+(m-j)*moment(j+1)==t*moment(j)
    assert low+u*moment(1)==0
    assert metric*m*(low*low+(2*low*u+u*u)*moment(1))==n
    assert metric*(low*low+2*low*u*moment(1)+u*u*moment(2))==-n/(m*d)
    for k in range(1,K+1):
        coefficients = [falling(t,2*k-l)*falling(m-t,l)*Q(1,falling(m,2*k))
                        for l in range(k+1)]
        assert all(c.positive() for c in coefficients)
        for j in range(k+1):
            assert sum(comb(j,l)*coefficients[l] for l in range(j+1))==moment(2*k-j)
    assert comb(m,2)==d*(d+1)//2
    assert comb(m,K)>comb(m,K-1)
    print("m =",m,"metric",metric,"t(m-t)",count_product,"third trace",Q(m-3,m)/metric)
    print("Ranks",*(comb(m,k) for k in range(K+1)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for parameters in [(12,3),(26,6),(196884,6)]:
        test(*parameters)
