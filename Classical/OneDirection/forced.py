# SPDX-License-Identifier: Apache-2.0
"""Exact checks for the unconditional lower bound in Forced.md."""
from fractions import Fraction as Q
if not __debug__: raise SystemExit('Run without -O.')
def powers(m):
    return (Q(196883),Q(0),Q(13858,3),899*m,Q(644,3)*m*m+Q(2050,9),
            Q(175,3)*m**3+Q(1075,9)*m)
def det(m):
    z=powers(m)
    a,b,c,d,e=[(m*z[j]+m**(j+1))/2-z[j+1] for j in range(5)]
    return a*c*e+2*b*c*d-c**3-a*d*d-b*b*e
def form(m):
    return m*(-Q(6061013600,3)+2847219960*m*m+1377274410*m**4+Q(97457085,2)*m**6)
base=Q(373,500)
# Degree at most 9 for the determinant. Compare at ten distinct inputs.
assert all(det(Q(j))==form(Q(j)) for j in range(10))
assert det(base)<0
def product(p,q):
    z=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):z[i+j]+=x*y
    return z
def test(m):
    p=product([-Q(9,100),1],[-Q(37,100),1])
    return sum(z*a for z,a in zip(powers(m),product([(1-m)/2,1],product(p,p))))
def coef(d):
    return -Q(3966661403459,900000000000)-Q(916051676483,1800000000)*d+Q(106859,500)*d**2-49*d**3
# Direct degree count gives at most 5.
assert all(test(base+j)==coef(Q(j)) for j in range(6))
assert Q(916051676483,1800000000)>Q(106859,500)
c=Q(255,257); t=Q(32,257)
assert c*c+t*t==1
U=c*c*(3+9*t)/8
V=c*c*(5-9*t)/8
assert V>0 and U>V/2
bound=(c*(1-2*t*t)+V/2+(U-V/2)*base)/2
assert bound>Q(14003,20000)
print('Hankel determinant and transverse eigenvalue tests passed. Mean slope exceeds',bound)

# Validate the two-sign expansion on orthogonal coordinates. Use a rational
# parametrization of the table constants as multiples of sqrt(3).
# m=sqrt(3) M, l=sqrt(3) L. The difference after averaging is
# quadratic in M,L,d. Check a full interpolation grid, including both
# coefficients of 1 and sqrt(3). The residual b,R terms are immediate.
from itertools import product as cartesian
for M,L,d in cartesian(map(Q,(-1,0,1)),repeat=3):
    total=cross=0
    for sign in [-1,1]:
        # In z^2 the v coefficient is sqrt(3)*V and the y coefficient is Y.
        V=(3*M-L)/4
        Y=-sign*3*L/2+d/4
        Dz=(V-sign*Y)/2
        zz=(3*V+sign*Y)/2
        zterm=c*c*Dz
        U=c*(1-2*t*t)
        W=c*c*t*zz
        total+=3*zterm*zterm+U*U/3+W*W
        cross+=2*U*W/3
    u0=c*c*(3*M+5*L)/8
    v0=c*(1-2*t*t)
    v1=c*c*t*9*(M-L)/8
    assert total/2==3*u0*u0+v0*v0/3+v1*v1+c**4*(3+t*t)*d*d/64
    assert cross/2==2*v0*v1/3
print('The two-sign projected square agrees on a full interpolation grid.')
# Spectral band in sections 4 and 5.
N=196883
M2=Q(13858,3)
assert Q(32,100)**2>Q(1,3)-base*Q(32,100)
assert M2/8>250*Q(32,100)
assert (Q(41,100)*Q(69,100))**2<Q(81,1000)
assert coef(0)<-Q(44,10) and -Q(916051676483,1800000000)+214 < -294
assert 250*Q(81,1000)*Q(193,1000)<Q(44,10) and 250*Q(81,1000)/2<294
g=product([-Q(9,100),1],[-Q(37,100),1])
weight=product(g,g)
assert weight[0]==Q(333,10000)**2 and weight[2:]==[Q(2782,10000),-Q(92,100),1]
assert Q(92,100)*899>2*Q(644,3)
assert sum(a*b for a,b in zip(weight,powers(Q(1))))>1118
k=10000
assert Q(81,1000)/1000<Q(1,k)
assert 2*k*(899+Q(7,3))/M2>2
assert M2+Q(7,3)==Q(13865,3)
beta=(3+t*t)/64
assert beta<Q(1,16)
assert c**4*2*beta*(Q(13865*k,3*N)-Q(7,3))/(k+2)>Q(21,10000)
assert c**4*(Q(3*k,4)-2*beta)/(k+2)>Q(72,100)
print('Family of 250 starting choices and the average on 10000 eigenvectors passed.')
assert sum(a*b for a,b in zip(weight,powers(base)))<1234
assert Q(35,10000)*1234<Q(44,10)
strong=bound+V*Q(35,10000)/2
assert strong>Q(701,1000) and strong**2>Q(4914,10000)
assert (c*(1-2*t*t)+U)/2>strong
print('Optional shifted trace bound passed.')
