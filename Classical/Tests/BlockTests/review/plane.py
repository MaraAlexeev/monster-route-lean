"""Rational plane certificate on the 14-level grid. No preassigned masses."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'../AxisMoments'))
from mixed_maximum import rhs
if not __debug__:
    raise RuntimeError("Enable assertions for certificate checks.")
A=Q(13858,3)
N=196883
a=Q(5,3)
n=Q(11,12)
hi=Q(155,3)
d=[76912,73865,1031,22652,5060,514,564,12048,1902,467,469,466,466,466]
I=range(14)
r=[Q(i+1,15)-Q(1,6) for i in I]
D=[Q(14-i,15) for i in I]
B=[1+x/a for x in r]
assert min(d)>=268 and min(B)>0 and min(D)>0
def denominator(i,j,k):
    return D[i]*B[j]*B[k]+D[j]*B[k]*B[i]+D[k]*B[i]*B[j]
def projected(i,mean_sq):
    return hi/d[i]+(A-hi)/N+(899-hi)*mean_sq/A
allow=2*a/(3*n)
lowest=min(denominator(*idx) for idx in product(I,repeat=3))
assert lowest==Q(5329,12500)
assert max(projected(i,r[i]**2/n) for i in I)<Q(252,1000)<allow*lowest
print('Minimum required threshold',allow*lowest,'is above 0.516. Zero-sum upper < 0.252.')
cap=Q(169,100)**2
assert max(projected(i,cap) for i in I)<Q(658,1000)
survive=[]
for i,j in product(I,repeat=2):
    threshold=allow*min(denominator(i,j,k) for k in I)
    if threshold<=Q(658,1000):
        survive.append((i,j))
assert survive==[(13,13)]
print('Mean cap leaves just pair (14,14).')
t=13
b=r[t]
l=min(r)
P=Q(1,4)
R=Q(1,30)
def U(z):
    return (z-l)*(z-P)**2/((b-l)*(b-P)**2)
def V(z,w):
    return (w-l)*(z-R)**2/((b-l)*(b-R)**2)
s=1/denominator(t,t,0)
q=1/denominator(t,t,t)-s
for j,k in product(I,repeat=2):
    assert s*U(r[j])+q*V(r[j],r[k])>=int(j==t)/denominator(t,t,k)
m0,m1,m2,m11,m3,m21=rhs(b)
first=(m3-(2*P+l)*m2+(P**2+2*l*P)*m1-l*P**2*m0)/((b-l)*(b-P)**2)
second=(m21-l*m2-2*R*(m11-l*m1)+R**2*(m1-l*m0))/((b-l)*(b-R)**2)
upper=s*first+q*second
assert upper<386<564<allow*d[t]
print('Per input at top, upper',upper,'<386. Allowance',allow*d[t],'>564.')
