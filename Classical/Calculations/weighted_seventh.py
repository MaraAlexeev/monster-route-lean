# SPDX-License-Identifier: Apache-2.0
"""Exact polynomial verification. Requires sympy. No tensor contractions are checked here."""
import sympy as S
m,z,six=S.symbols("m z six")
R=S.Rational
s=m*m
n=196883
A=R(13858,3)
M=[n,0,A,899*m,R(644,3)*s+R(2050,9),R(175,3)*m**3+R(1075,9)*m,six,
   R(7,4)*m*six-R(637,54)*m-R(2513,36)*m**3-R(301,12)*m**5]
T=[f-m**k for k,f in enumerate(M)]
H=S.Matrix(3,3,lambda i,j:T[i+j])
D=S.factor(H.det())
assert S.expand(D-R(92,3)*(2343*s+6724)*(526604-8319*s))==0
a,b,c=[S.factor(f) for f in -H.adjugate()*S.Matrix(T[3:6])/D]
P=z**3+c*z**2+b*z+a
rho=S.factor(R(7,4)*m+2*c)
assert S.cancel(rho-5*m*(91509*s+8188604)/(92*(526604-8319*s)))==0
def integral(poly):
    return S.cancel(sum(u*T[i] for i,u in enumerate(reversed(S.Poly(poly,z).all_coeffs()))))
for k in range(3):
    assert integral(z**k*P)==0
# rho-D dependence cancels the only unspecified trace.
V=integral((rho-z)*P**2)
assert not V.has(six)
wanted=m*(2116-141*s)*(2343*s+6724)*(3009*s+5776)*(8319*s+37156)/(6348*(526604-8319*s)**2)
assert S.cancel(V-wanted)==0
assert 2*5*8188604>92*526604
p0=S.Poly(P.subs(m,0),z)
assert p0.as_expr()==z**3-R(25,507)*z
assert R(13858,3)*507/25==R(2342002,25)
print("Hankel determinant, cubic orthogonality, rho, seventh factorization and zero case passed.")
print("Polynomial at m=0:",p0.as_expr())
print("Seventh defect:",S.factor(V))
