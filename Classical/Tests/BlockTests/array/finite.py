"""A fourth difference erases the low-order tests."""
from fractions import Fraction as Q
from math import factorial
b=[1,-4,6,-4,1]+[0]*9
r=[Q(i,15)-Q(1,6) for i in range(1,15)]
def moment(m):return sum(t*z**m for t,z in zip(b,r))
assert all(moment(i)==0 for i in range(4))
assert moment(4)==Q(factorial(4),15**4)
assert all(moment(i)*moment(j)==0 for i in range(8) for j in range(8-i))
print("Moments through degree 3 vanish. Fourth moment",moment(4))
print("Two-slot tests through total degree 7 vanish. First (4,4) coefficient",moment(4)**2)
from math import comb
b=[(-1)**i*comb(13,i) for i in range(14)]
assert all(moment(i)==0 for i in range(13))
assert all(moment(i)*moment(j)==0 for i in range(26) for j in range(26-i))
assert moment(13)==-Q(factorial(13),15**13)
print('All fourteen levels. Two-slot tests through total degree 25 vanish. Degree (13,13) coefficient',moment(13)**2)
