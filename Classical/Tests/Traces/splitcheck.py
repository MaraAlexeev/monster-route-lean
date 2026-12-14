"""Only scalar tests for splitting and iteration. No claim realizing a table."""
from gap import *
h=list(map(F,'0.0624124343284105 0.08760008438716238 0.18248612638057396 0.28205752810645796 0.4293053362707346 0.5373395598825378 0.8645326621137522'.split()))
d=[38703,74963,50002,13443,2656,15353,1762]
assert sum(d)==196882
r=F(1,10**9)
assert all(F(3,50)<x-r<x+r<F(87,100) for x in h)
def L(x,j):
 return x**j if j<6 else x**7-F(49,12)*x**6
def D(x,j):
 return j*x**(j-1) if j<6 else 7*x**6-F(49,2)*x**5
J=[[d[i]*D(h[i],j) for i in range(6)]+[F(k==j) for k in range(1,7)] for j in range(1,7)]
for i in range(6):
 J[i]=[v/J[i][i] for v in J[i]]
 for j in range(6):
  if i!=j:J[j]=[x-J[j][i]*y for x,y in zip(J[j],J[i])]
C=[a[6:] for a in J]
assert max(sum(abs(y) for y in x) for x in C)<F(1,2)
t=mm.moments(F(2))
res=[sum(a*L(x,j) for a,x in zip(d,h))-t[j if j<6 else 7] for j in range(1,7)]
assert max(abs(z) for z in res)<F(4,10**10)
# Each test function has absolute second derivative below 165 on [0,1].
assert F(1,2)*165*sum(d)*r<F(1,50)
assert F(1,2)*max(abs(z) for z in res)+r/F(50)<r
print('Contraction validated. Scalar moments 1 through 5 and adjusted seventh, all transverse energies in (0.06,0.87).')
