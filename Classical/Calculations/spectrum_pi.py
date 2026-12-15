# SPDX-License-Identifier: Apache-2.0
from certify import *
q2=S.Symbol("q2");D=S.Symbol("D")
Q=R
r=u-Q(1,3); n=1-3*t*t; f=3*u*t; b=f-t; m=f-3*t+6*t**3
h=r*(b-t); k=r-4*t*b+4*t*t*n; d=r-2*t*b; w=r*r*n-2*r*t*b+t*t*r
q=r*(r-Q(1,3))+D
aa=r*(r-Q(1,3))**2+2*(r-Q(1,3))*D+q2
C2=4620*n; C4=216*k+228*n*n
_,D2,D3,D4,E=traces(u,t)
D4+=12*D;E+=166*D
J=38*aa+Q(164,3)*b*h-144*h*r*t-2*d*r*r+Q(134,3)*d*r+Q(62,3)*n*q+24*q*r+98*q*t*t
A2=aa-2*t*r*h+2*t*t*q
A3=r*r*d-2*t*r*h+t*t*q
M=S.Matrix([[196884,0,C2,4620*r],[0,4620*r,D2,900*q],[C2,D2,C4,E],[4620*r,900*q,E,216*aa+228*r*r]])
a=S.Matrix([D2+4620*t*b,E-282*D+900*t*h,D4+t*D3,J-52*(A2-A3)-Q(52,3)*(n*q-2*b*h+r*d)+t*(216*(r*h-t*q)+228*b*r)])
s=S.Matrix([-Q(1,1000),Q(8,1000),Q(7,100),Q(1,8)])
pr=S.expand((2*s.T*a-s.T*M*s)[0])
c=S.Symbol("c")
T,C=mixed(u,t,c)
T=S.expand(T+C*D+38*c*c*q2+2*c*c*pr)

# Check the two rotated words directly by polarization.
A1=(r+t*t)*q-3*t*r*h
assert S.expand(216*(q-2*t*h+2*w)+228*(n*r+2*b*b)-3*E+282*D)==0
assert S.expand(12*(4*A1+2*A2+4*A3)+24*(n*q+6*b*h+3*r*d)-2*J+52*((2*u-1)*D+q2))==0
assert S.expand(a[3]-J+52*((2*u-1)*D+q2)-t*(216*(r*h-t*q)+228*b*r))==0

# Rational measure on zero and two opposite pairs.
u0=Q(51,100)
m2=4620-2*u0
m4=216*u0+156-2*u0**2
lo,hi=Q(1,25),Q(1,16)
mf=(m4-lo*m2)/((hi-lo)*hi)
ms=(m2-hi*mf)/lo
mz=196882-mf-ms
assert min(mz,ms,mf)>0 and hi<u0/3
assert ms*lo**2+mf*hi**2==m4
print('masses for zero, ±1/5, ±1/4 (pairs combined)',mz,ms,mf)

# Exact estimates from SpectrumPI.
L,H=Q(1,2),Q(5,9)
v=S.Symbol("v")
basic=1552-3288*u+(14076*u-3660)*v-7200*v*v+Q(2,5)*v*(19260*u+8460-44640*v)+Q(1,25)*v*(74868-196884*u+366048*v)
assert S.expand(basic).coeff(v,2)<0
assert min(basic.subs({u:i,v:j}) for i in (L,H) for j in (Q(1,25),Q(1,3)))>100
assert 2*(H+Q(9,4))*(Q(3,4)+Q(58,100))**2<100
assert (Q(9,4)-Q(1,3))**2>16*(H-Q(1,3))
T=T.subs(c,18)
P=T.subs({D:0,q2:0})
assert S.expand(T-P-7857*q2-D*(Q(1809639,125)-26406*u-17496*t*t))==0
assert Q(1809639,125)-26406*H>-193
assert bernstein(P-88-12500*t*t,(u,t),[(L,H),(0,Q(1,5))])==1
assert all((193+17500*j)**2<18000*(3+1500*j) for j in (0,Q(1,25)))
assert min(i-9*i*i/25 for i in (L,H))>=Q(41,100)
assert 6857*Q(41,200)>1400
gap=85+11000*t*t+1400*(l-H)**2-(Q(3,4)+t)**2*(Q(250,9)+(l+H)*(18*l-5)**2)
assert bernstein(gap,(l,t),[(H,Q(9,4)),(0,Q(1,5))])==2
print('5/9 certificate passed')
