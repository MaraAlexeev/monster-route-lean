# SPDX-License-Identifier: Apache-2.0
"""Independent Hessian calculation, using only rational arithmetic."""
from fractions import Fraction as F
h=F(13,23); j=1-h; S=F(5,14)
A=j*j+S*(3+h)**2+36*S*h*j
assert A == F(1270,161)
# L_x x² = A x
assert S*(4*(3+h)+18*j)== A == j+3*S*(3+h)+18*S*h
# Odd tangent rotation
odd_loss=46*h*j
# Even tangent r, Usym/s, Vsym/(s c d), with s²=S,c²=h,d²=j
M=[[4*j,0,6],[0,4*(3+h),18],[6,18,(j+3*S*(3+h))/(S*h*j)]] # L_{x²}
T=[[0,4,3/h],[1,3,3/j]] # L_x in odd pair coords, rows divided by c,d
G=[1,1/S,1/(S*h*j)]
b=[j,3+h,6]
D=[[2*A*G[i]*(i==k)+9*b[i]*b[k]-2*M[i][k]-4*sum(t*row[i]*row[k] for t,row in zip([h,j],T)) for k in range(3)] for i in range(3)]
def minors(B):
 a,b,c=B[0]; d,e,f=B[1]; g,h,i=B[2]
 return a,a*e-b*d,a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
print('odd loss',odd_loss,'even loss',D,'leading minors',minors(D))
for q in [0,5]:
 Ds=[[D[i][k]-q*G[i]*(i==k) for k in range(3)] for i in range(3)]
 print('minors after subtracting',q, minors(Ds))
 assert min(minors(Ds))>0 and odd_loss>q
# Off the algebra. x = a(p+ − q+) + b(p− − q−), a+b=8c/√70, a−b=4d/√14.
alpha2=64*h/70; beta2=16*j/14
# x² = rho*r + a'(p+ + q+) + b'(p− + q−), a'+b'=4(3+h)/7, a'−b'=12√5 cd/7.
C=4*(3+h)/7
D2=F(720,49)*h*j
rho=j-C/4
assert alpha2>=beta2 and C*C>=D2 and rho<0
ambient_loss=2*A-4*alpha2-4*C
print('ambient loss lower bound',ambient_loss, 'rho',rho)
assert ambient_loss>5
