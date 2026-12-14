"""Check interpolation on all axis fusion types."""
from fractions import Fraction as F
def solve(A,b):
    A=[r+[y] for r,y in zip(A,b)]
    for i in range(len(A)):
        j=next(j for j in range(i,len(A)) if A[j][i])
        A[i],A[j]=A[j],A[i]
        A[i]=[t/A[i][i] for t in A[i]]
        for k in range(len(A)):
            if k!=i:A[k]=[a-A[k][i]*b for a,b in zip(A[k],A[i])]
    return [r[-1] for r in A]
def l(i):return F(3*i-2)
b=F(92)
n=F(564)
def row(t):
    a,b,c=t
    return [F(1),a+b+c,a*a+b*b+c*c,a*b+b*c+c*a]
def c(t):
    return sum(x*x*(sum(t)-x) for x in t)
allowed=[(0,0,0),(0,1,1),(0,8,8),(1,1,8)]
lst=[tuple(map(l,t)) for t in allowed]
D=[l(i) for i in (0,1,8)]
for fn,K,L in ((c,F(50,3),F(448,3)),(lambda v:v[0]*v[1]*v[2],14,F(350,9))):
    print('coeff',X:=solve(list(map(row,lst)),list(map(fn,lst))))
    def residual(t):return fn(t)-sum(v*w for v,w in zip(X,row(t)))
    Y=[residual((b,r,r))*r/n-(K if fn==c else F(K,3))*r*r for r in D]
    print('Y',Y)
    a=(Y[1]-Y[0])/(D[1]-D[0])
    d=Y[0]-D[0]*a
    print('linear',a,d,'error',Y[2]-D[2]*a-d)
    rr=residual((b,b,b))*b/n-3*((K if fn==c else F(K,3))*b*b+a*b+d)-L*n
    assert rr==0 and Y[2]-D[2]*a-d==0
    if fn==c:
        assert X==[258,150,F(-23,2),61]
        assert a==F(311,2) and d==F(-44,3)
    else:
        assert X==[-17,-7,F(3,4),F(-7,2)]
        assert a==F(-73,12) and d==F(-22,3)
    print('xxx loss',rr)
