# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic only. Run with PYTHONPATH=../weight-two-sympy python3 -B sectional_checks.py."""
from sympy import Rational as R
import sympy as sp
g,s,Q,H,C,A,h,j,e,c,t=sp.symbols('g s Q H C A h j e c t')
N=g+s
J=g*s+Q
P=g*g+2*g*s+Q
F=2*g*N+C/2-A/2
D=[8*N+4*g+3*A+2*C+8*g*N-8*h,36*(2*A-C/2+P+g*g),576*A+288*(2*J-C)+36*(Q-H+C),2304*P+1152*J+144*Q]
X=[4*N-3*A+C+4*g*N-4*h,-24*(-F+3*A/2),-288*A-72*(2*J-C),-1152*P-288*J]
U=[-2*C-5*H+5*Q-4*h,-36*(C+H-Q),-288*C-72*(Q+H-C),-1152*J-288*Q]
def proj(R):
 return sp.expand(R[0]-R[1]/8+R[2]/112-R[3]/2016)
sub={H:J-t,C:J+c,A:P+e}
d,x,l=[sp.expand(proj(R).subs(sub)) for R in (D,X,U)]
G=sp.Matrix([[d,x,l],[x,2*(N-h)+2*e/7,-2*h+2*c/7],[l,-2*h+2*c/7,2*(s-j)+2*(c+t)/7]])
a,b=sp.symbols('a b')
M=sp.Matrix([1,a,b])
V=sp.expand((M.T*G*M)[0])

def eq(lhs,rhs):
    assert sp.expand(lhs-rhs)==0,sp.expand(lhs-rhs)

eq(d,12*g+8*s-3*g**2+5*g*s/4-8*h-6*e/7+2*c+9*t/28)
eq(x,4*N-g*N+3*e/7+c/7-4*h)
eq(l,4*c/7+8*t/7-4*h)
norm=V.subs({a:R(1,2),b:-1})
eq(norm, -4*g**2+33*g/2+(R(29,2)+g/4)*s-5*h/2-2*j-5*e/14+c-47*t/28)
W=sp.expand(norm.subs(c,t-g*s-2*g*h+g*j))
eq(W.subs(j,s-h),-4*g**2+33*g/2+(R(25,2)+g/4)*s-(3*g+R(1,2))*h-5*e/14-19*t/28)
V1=sp.expand(W.subs(j,s-h).subs({e:0,t:0,h:0,s:R(2,3)*(8-g)}))
eq(V1,-(25*g*g-57*g-400)/6)
assert V1.subs(g,R(16,3))==-R(32,27)
opt=sp.expand(V.subs({a:(g-4)/2,b:-1}).subs(c,t-g*s-2*g*h+g*j))
eq(opt.coeff(j),g*(12-g)/7-2)
v2=sp.expand(opt.subs(j,s-h).subs({e:0,t:0,h:0,s:R(2,3)*(8-g)}))
eq(v2,-g*(g*g+31*g-192)/6)
control={g:R(41,10),s:1,h:0,j:0,e:3,c:-1,t:4}
assert G.subs(control).is_positive_definite
assert sp.Matrix([[e,c],[c,c+t]]).subs(control).is_positive_definite
for expr in [8-g-3*s/2+9*h/8,s-j-h,t,2*g*s-t,t-c-g*(s+2*h-j),g*(2*s+h-2*j)-2*t-c]:
    assert expr.subs(control)>=0
print("Sectional Gram, second variation certificate, optimized variant and negative control passed.")

# Conditional row estimate
v,b=sp.symbols("v b")
n=196883
A=R(13858,3)
amax=R(233,240)
B2=R(51076,4893)
assert B2*amax==R(80,7)*(1-R(14,240))**2
slope=amax/2-(3-2*amax)*R(7,226)
assert slope==R(24551,54240)>R(9,20)
r=6
gamma=R(5,2)
q=1+r*v/1024
u=R(3,8)
cost=sp.expand(n*q*q+2*q*r*A+u*u*v*A+r*r*(644*b/3+R(2050,9))+1798*u*r*v
               -2*gamma*(61008*q+r*(684*b+1312)+3720*u*v)
               +gamma**2*(19024+3036*b)-(q+r*b+u*v)**2)
eq(cost,35014+6171*b-36*b**2-585*b*v/128+866961*v**2/131072-183807*v/128)
for bb in (0,11):
    for vv in (0,11):
        assert cost.diff(b).subs({v:vv,b:bb})>5300
        assert cost.diff(v).subs({v:vv,b:bb})>-1490
assert R(9,20)*5300-1490>0
assert cost.subs({b:B2,v:B2})<80741
assert 196882-80741==116141
assert 116141-100627>5*R(61008,20)
print("Conditional five-percent bound passed.")

# Matrix rank lower bound
H=R(155,3)
L=R(845,3)
B2=R(8464,564)
r=600
p2=(L-H-(A-H)*r/n)*A/(899-H)
assert p2==R(101263110,85963)
resid=644*b/3+R(2050,9)-A*A/n-899**2*b/A-20*((1-899/A)*b-A/n)+100*(1-1/R(n)-b/A)
assert resid.diff(b)>0 and resid.subs(b,B2)<574
assert p2**2/r>R(4809,100)**2
assert (A-10)**2*r/n**2<R(574,1000)**2
assert (889/A)**2*p2*B2<R(25589,1000)**2
assert 574*(1-p2/A)<R(20680,1000)**2
assert 100*R(8,564)<R(1191,1000)**2
assert 574+25589+20680+1191<48090
assert 4*p2/r>(889/A)**2*B2
assert 2*16+44*4+8192*R(1,4)==564*4
assert 156*16+98304*R(1,4)==12*564*4
print("Skew rank bound and reference frequency counts passed.")

# Pairing two axes, including row moments in each direction
energies=(0,R(1,16),R(1,2))
joint=[[46851,47104,2300],[47104,47104,2048],[2300,2048,23]]
assert list(map(sum,joint))==[96255,96256,4371]
for k,m,expected in [(1,1,R(1271,4)),(2,1,R(403,8)),(1,2,R(403,8)),(2,2,R(197,32))]:
    assert sum(joint[i][j]*energies[i]**k*energies[j]**m for i in range(3) for j in range(3))==expected
for ratio in [R(i,200) for i in range(201)]:
    N=(47*(1+ratio**2)-2*ratio)/192
    rows=[((2*(h+ratio**2*k)-(h+ratio*k)**2)/N,joint[i][j])
          for i,h in enumerate(energies) for j,k in enumerate(energies)]
    rows.append((0,1))
    assert sum(z*m for z,m in rows)==61008
    remaining=96256
    tail=0
    for z,m in sorted(rows):
        take=min(remaining,m)
        tail+=z*take
        remaining-=take
    assert tail==(5704*ratio**2+2300*min(3*ratio**2/4,R(31,256)))/N
assert tail==R(49941,4)
print("Joint two-axis table and 201 samples of the exact path passed.")

u=sp.symbols("u")
eq(19024+3036*(2*u-R(1,3))-(24*u+12)-(9216+2304*u),8784+3744*u)
assert 8784+3744*4==23760
a=R(7,11)
floor=24576+30240*a-23760*a*a-R(100627,4)
assert floor==R(397807,44)
assert 1-floor/61008<R(852,1000)
assert (floor-3103-61008*R(159,1000)**2)>0
assert (floor-3103-61008*R(159,1000)**2)**2>4*3103*61008*R(159,1000)**2
print("Matrix family tail obstruction passed.")
