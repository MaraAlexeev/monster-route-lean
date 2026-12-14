# SPDX-License-Identifier: Apache-2.0
"""Rational verification of NearFlat.md. No solver or assumed energy grid."""
import sys
# Adapted from Classical/Tests/Cubic/peak/check.py for the stronger primary estimate.
from fractions import Fraction as F
from math import comb
from pathlib import Path
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(root/'../AxisMoments'),str(root/'Cubic/global')]
import mixed_maximum as mm
from mixed_trace import check, specialized
A,B,H=F(4,15),F(3,5),F(471,500)
q=(1-A)*(1-B)
C0,C1=F(207,40),F(26,5)
D=9  # bidegree bound after clearing the positive denominator n
nodes=[F(i,D) for i in range(D+1)]
def g(h):
    return (h-A)*(h-B)/q
def P(c,h):
    return h*(1-h)*(F(5,2)+7*c/24-F(26,15)-h)*(h-A)**2*(h-B)**2
def L(c,h):
    return F(7616,5)*h-14770*h**2+49682*h**3-67798*h**4+31525*h**5-592000*P(c,h)
def scalar(c):
    poly=mm.mul([0,1],[1,-1],[F(5,2)+7*c/24-F(26,15),-1],[-A,1],[-A,1],[-B,1],[-B,1])
    assert poly[6]+7*c/12+7*(2-c/6)/4==0
    t,n,a=c/12,c*(24-c)/48,2-c/6
    # The sixth primary trace is set to zero since its coefficient cancels.
    T=[196883,0,F(13858,3)*n,899*a*n,F(644,3)*a*a*n+F(2050,9)*n*n,
       F(175,3)*a**3*n+F(1075,9)*a*n*n,0,
       -F(637,54)*n**3*a-F(2513,36)*n*n*a**3-F(301,12)*n*a**5]
    M=[sum(comb(k,j)*t**(k-j)*T[j] for j in range(k+1))-(a+t)**k for k in range(8)]
    alt=mm.moments(c)
    assert M[:6]==alt[:6] and mm.dot(poly,M)==mm.dot(poly,alt)
    PS=mm.dot(poly,M)
    hg=mm.dot(mm.mul([0,1],[-A,1],[-A,1],[-B,1],[-B,1]),M)/q**2
    LS=F(7616,5)*M[1]-14770*M[2]+49682*M[3]-67798*M[4]+31525*M[5]-592000*PS
    return (12900-hg,F(21,10)-PS,LS)
def coef(c,h):
    t=c/12;n=c*(24-c)/48;a=2-2*t
    mm.b=a;mm.n=n
    r=h-t
    z0,z1,z2,z11,z3,z21=mm.rhs(r)
    u=2*t-A-B
    v=(t-A)*(t-B)
    f61=F(116,3)*n*a*r+F(77,9)*n*n-F(23,3)*n*r*r+F(38,3)*n*a*a+37*a**3*r+16*a*r**3-53*r**4
    d4=f61/3-r*r/n*(a*a-r*r)**2
    gdiff=(d4+2*u*(z3-z21)+u*u*(z2-z11))/q**2
    l=((z3+(t+u)*z2+(v+t*u)*z1+t*v*z0)/q)
    return [z0, z1+t*z0, z2+2*t*z1+t*t*z0, z3+3*t*z2+3*t*t*z1+t**3*z0,l,gdiff,l-gdiff]
def tests(c,h,kind):
    n=c*(24-c)/48
    m=coef(c,h)
    U=(m[3]-F(4,5)*m[2]+F(4,25)*m[1])/(H*(H-F(2,5))**2)
    Di=m[-1]-2*((m[2]-(A+B)*m[1]+A*B*m[0])/q-m[-3])
    ell=(3*h-2)*g(h)
    if kind=='high':
        return [n*(1200-U),n*(Di-35300*(1-h)-L(c,h)),
                P(c,h)-F(6,100)*(1-h),9*(1-h)-1+h*g(h)**2,
                1-h-ell+g(h)**2,g(h),1-g(h)]
    phi=ell+(2*g(h) if kind=='positive' else 0)
    return [n*(1200-U),n*(-U*phi-L(c,h)),phi]

# Convert rational interpolants to Bernstein basis on a rescaled [0,1].
def transform():
    power=[mm.lagrange(nodes,u) for u in nodes]
    return [[sum(F(comb(k,i),comb(D,i))*col[i] for i in range(k+1))
             for col in power] for k in range(D+1)]
matrix=transform()
def bern(v):
    return [mm.dot(row,v) for row in matrix]
def prove(v,level=0):
    if min(v)>=0: return 1
    assert level<18 and v[0]>=0 and v[-1]>=0,(level,v)
    tri=[v]
    for _ in range(D):
        w=tri[-1]
        tri.append([(a+b)/2 for a,b in zip(w,w[1:])])
    return prove([w[0] for w in tri],level+1)+prove([w[-1] for w in tri[::-1]],level+1)
def grid(a,b):
    return [a+(b-a)*u for u in nodes]
def main():
    check(6)
    assert specialized(6)=={(1,1,1):F(116,9),(2,0,0):F(77,27),(1,0,2):-F(23,9),
        (1,2,0):F(38,9),(0,3,1):F(37,3),(0,1,3):F(16,3),(0,0,4):-F(53,3)}
    cs=grid(C0,C1)
    low=[min(bern(row)) for row in zip(*(scalar(c) for c in cs))]
    assert min(low)>0
    assert low[2]>18000
    print("Three strict scalar margins",*[str(v) for v in low])
    for a,b,kind in [(0,A,'positive'),(A,B,'negative'),(B,H,'positive'),(H,1,'high')]:
        vals=[[tests(c,h,kind) for h in grid(a,b)] for c in cs]
        count=0
        for j in range(len(vals[0][0])):
            block=[bern([t[j] for t in row]) for row in vals]
            for line in zip(*[bern(col) for col in zip(*block)]):
                count+=prove(line)
        print('Certified',a,b,kind,'Bernstein segments',count)
    assert 12900+9*F(210,6)<13250
    assert 9*(2-C0/6)*24/(C0*(24-C0))*13250+1200<35300
    assert 8/C0 == F(320,207)
    print("All inequalities passed")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Please enable assertions")
    main()
