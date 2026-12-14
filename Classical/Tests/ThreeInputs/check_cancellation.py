"""Check the three-input calculation by rational polynomial interpolation."""
from fractions import Fraction as F
from itertools import product

c, d, t = F(10,87), F(788,29), F(10,3)
assert F(50,29) * (F(110,87) * (-22) - F(370,87) * 4) == F(-65000,841)
def L(a,r,s,ar,as_,rs,A_R,A_S,R_S,triple,A,R,S):
    return (568*a*r*s + 4*A-22*R+4*S + 98*a*rs-106*r*as_-18*s*ar
            + t*triple + t*s*A_R-10*a*R_S-26*t*r*A_S)

# The substituted expressions in x have degree at most five.
# G,D,E,J enter linearly, so their values 0,1 suffice.
for x in map(F,range(6)):
    beta = 6*x*(146828*x*x+1963)/145
    b = 2*(662047452*x**4+7452657*x*x+1025)/F(2175)
    j = 2*(2505484044*x**4+25250349*x*x-6325)/F(37845)
    m = c+d*x*x
    n = c*beta+d*x*m
    h = c*b+d*x*n
    assert L(x,x,x,m,m,m,1,1,1,beta,n,n,n) == 0
    assert L(x,x,m,m,n,n,1,beta,beta,b,h,h,j) == 0
    assert L(x,m,x,n,m,n,beta,1,beta,b,h,j,h) == 0
    if x == 0:
        assert j-m*m+b/3 == F(-28,841)
    for G,D,E,J in product((0,1),repeat=4):
        a = L(x,x,n,m,h,h,1,b,b,G,D,D,E)
        r = L(x,n,x,h,m,h,b,1,b,G,D,E,D)
        s = L(x,m,m,n,n,j,beta,beta,b,G,J,E,E)
        q = L(m,x,m,n,j,n,beta,b,beta,G,E,J,E)
        assert -4*a-9*r+11*s+2*q == -F(84456,4205)*x*(564*x*x-1)*(2343*x*x+25)

z = F(1,564)
assert 6*(146828*z+1963)/145 == 92
assert 2*(662047452*z*z+7452657*z+1025)/2175 == 92**2*z
print("Three-input coefficient checks passed, including the zero exclusion.")

# The separate fixed point estimate, spectral gap and degree arithmetic.
A = F(13858,3)
for delta in (F(6,100), F(64,1000)):
    m, M = 1-delta, 1+delta
    gamma = (M*M-m*m)/(M*M+m*m)
    slack = 744/A-F(131,338)*4*(M*M-m)/(M*M+m*m)-F(93,169)*gamma**2
    assert slack > 0 and 1-1798/A > delta
    print("Spectral slack at",delta,"is",slack)
N = 196883
b = N//2
assert b*(N-b+2)+N+6 == 9691122693
assert 6*F(845,13858) + 2*F(2697-845,13858)*F(23,10) == F(33973,34645) < 1
