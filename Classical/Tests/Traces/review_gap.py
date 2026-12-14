"""Independent mixed-energy estimates, with rational bivariate polynomials."""
from fractions import Fraction as R
from collections import defaultdict
from math import comb
from itertools import product
class Poly(dict):
    def __init__(self,v=0):
        if isinstance(v,dict):
            super().__init__({k:t for k,t in v.items() if t})
        else:super().__init__({(0,0,0):R(v)} if v else {})
    def __add__(a,b):
        r=defaultdict(int,a)
        for k,t in Poly(b).items():r[k]+=t
        return Poly(r)
    __radd__=__add__
    def __neg__(a):return Poly({k:-t for k,t in a.items()})
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        r=defaultdict(int)
        for k,t in a.items():
            for j,u in Poly(b).items():
                r[tuple(x+y for x,y in zip(k,j))]+=t*u
        return Poly(r)
    __rmul__=__mul__
    def __truediv__(a,b):return a*R(1,b)
    def __pow__(a,m):
        return Poly(1) if not m else a*a**(m-1)
    def part(a,i):
        return Poly({(0,y,z):t for (x,y,z),t in a.items() if x==i})
    def interval(a):
        assert all(i==k==0 for i,j,k in a)
        m=a.get((0,0,0),0)
        return (m+sum(min(0,v) for (i,j,k),v in a.items() if j),
                m+sum(max(0,v) for (i,j,k),v in a.items() if j))
X,Y,Z=(Poly({m:R(1)}) for m in [(1,0,0),(0,1,0),(0,0,1)])
res=X*(X-1)**2*(X-8)**2
H=X*(8-X)**2*(12-5*X)
Q=sum(x*((x-1)**2*(x-8)**2+(17-x-(y+z-5)**2)**2)
      for x,y,z in [(X,Y,Z),(Y,Z,X),(Z,X,Y)])
c=R(1,2)+Y/1000000
a=2-c/6
A=R(13858,3)
n=c*(24-c)/48
t=c/12
r=X/16-t
# Raw mixed moments. Adjacent YY from polarization, subtracting the other term.
sep=-14*a*a*r+70*a*r*r/3+49*r**3+245*n*r/9+10*a*n/3
total=35*(2*a*a*r+4*a*r*r+4*r**3)/3+215*(n*a+3*n*r)/9
raw={(0,0):A,(1,0):899*r,(2,0):496*a*r/3+148*r*r/3+965*n/9,
     (1,1):992*r*r/3-116*a*r+40*n/3,(3,0):total-sep,(2,1):sep}
def C(i,j):
    return n*raw[max(i,j),min(i,j)]-r*r*(a**i*r**j+a**j*r**i)
def mixed(j,k):
    return 16**(j+k)*sum(comb(j,u)*comb(k,v)*t**(j+k-u-v)*C(u,v)
             for u,v in product(range(j+1),range(k+1)))
p=Poly(0)
for exps,w in Q.items():
    i,j,k=sorted(exps,reverse=True)
    p+=w*X**i*mixed(j,k)
assert max(sum(m) for m in p)==7
D=p.part(7)
p-=X**2*res*D
B=p.part(6)
p-=X*res*B
print("residual multipliers",D,B)
assert D==Poly(R(-3,64))
assert B==Poly(-9)+c/2
assert max(m[0] for m in p)==5
M=[196883,0,A*n,899*a*n,644*a*a*n/3+2050*n*n/9,
   175*a**3*n/3+1075*a*n*n/9]
J=[16**i*(sum(comb(i,j)*t**(i-j)*M[j] for j in range(i+1))-(a+t)**i)
   for i in range(6)]
def evalsum(z):return sum(J[i]*z.part(i) for i in range(6))
for f,l,u in [(n,R(61,250),R(1,4)),(evalsum(H)/343,96255,96257),
              (evalsum(res),-1,44),(evalsum(p),-1,402600)]:
    a0,b0=f.interval()
    print(float(a0),float(b0))
    assert a0>l and b0<u
print("Mixed estimates verified")
