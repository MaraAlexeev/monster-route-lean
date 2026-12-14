"""Arithmetic checks for AxisCubic.md. Run with assertions enabled."""
import itertools
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
from fractions import Fraction as R
n=196883
A=R(13858,3)
def poly(a,b,c):return a*b*c-R(3,4)*(a*a+b*b+c*c)+R(7,2)*(a*b+b*c+c*a)+7*(a+b+c)+17
def r(t):return R(14,3)*t*t-R(73,12)*t-R(22,3)
def Q(s):
    return (899*s*s+(2*899+7*A)*s+14*A+R(22,3)*n-2*r(s))/(R(14,3)*A+R(350,9))
def matrix(s,q):
    j=R(1930,9)*s-R(1085,6)+R(7,2)*R(1930,9) - (R(14,3)*899*s-R(73,12)*A+R(350,9)*s)
    k0=-R(965,6)*q+R(7,2)*R(40,3)*q+17*A
    k1=R(40,3)*q-R(3,2)*R(496,3)*s-R(7,2)*116*s+7*(1798+A)+R(44,3)
    k2=-116*s-R(3,4)*(R(296,3)+A)+R(7,2)*(R(992,3)+1798)+R(73,6)
    k3=R(992,3)-R(28,3)
    return [k0,k1,k2,k3,j]
def equations(s):
    q=Q(s)
    k0,k1,k2,k3,j=matrix(s,q)
    return [n*k0+A*q*k2+899*s*q*k3+j*q,k0+k1*s+k2*s*s+k3*s**3+j*q,poly(s,s,s)*s-3*q*r(s)-R(350,9)*q*q]
def coeff(f):
    return [sum(R((-1)**(i-j)*__import__('math').comb(i,j),__import__('math').factorial(i))*f(j) for j in range(i+1)) for i in range(6)]
def normal(f):
    a,b,c,d=coeff(f)[:4]
    return [a,b-c+2*d,c-3*d,d]
def reduce(z,p):return (z.numerator *pow(z.denominator,-1,p))%p
rows=[normal(lambda s: equations(s)[i]) for i in range(2)]
allowed={(-2,-2,-2),(-2,22,22),(-2,1,1),(22,1,1)}
triples=itertools.combinations_with_replacement((-2,22,1),3)
assert {t for t in triples if poly(*t)==0}==allowed
for t in range(4):
    assert t*poly(92,t,t)-564*r(t)==94*(t+2)*(t-22)*(t-1)
d=R(350,9)
assert 92*poly(92,92,92)==3*564*r(92)+d*564**2
assert 92*poly(92,92,92)!=3*564*r(92)+(d+1)*564**2
M2=R(92**2,564)
assert d-(M2-14)*M2>23
assert R(1930,9)+R(14*899,3)+d==R(40038,9)
assert R(40038,9)>R(116,3)
assert normal(Q)==[R(u,388724) for u in (27152892,614619,16014,0)]
assert Q(92)==564 and equations(92)==[0,0,0]
assert [[reduce(z,5) for z in row] for row in rows]==[[0,0,2,4],[4,4,2,0]]
assert all(sum(t**i*u for i,u in enumerate(row))==equations(t)[j] for t in range(7) for j,row in enumerate(rows))
assert all(92**k+96255*(-2)**k+4371*22**k+96256==total for k,total in enumerate((n,0,A*564)))
assert 2*n+3==393769
print("Exact arithmetic verified.")
