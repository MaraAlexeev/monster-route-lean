"""Blockwise projection of the affine weighted skew test. Standard library."""
from pathlib import Path
import sys
from fractions import Fraction as Q
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'Averages/review'))
import recheck as ref

def projection(d,r,n,a,U,H,p,q,upper=False):
    # Result is subtracted from L or 282*norm−L (L as in Reviewer2).
    I=range(len(d))
    C={}
    for i,j in product(I,repeat=2):
        b=r[j]*U[i,j]-H[i,j]-(i==j)*d[i]*r[i]/3
        C[i,j]=(-282*(i==j)*d[i]*r[i]-b) if upper else b
    m=[d[i]*(a*r[i]-r[i]**2+n/3) for i in I]
    if upper:m=[282*n*d[i]-v for i,v in enumerate(m)]
    for i in I:
        assert m[i]>=0
        if m[i]==0:assert all(C[i,j]==0 for j in I)
    return [[sum((p+q*r[i])*C[i,j]*C[i,k]/m[i] for i in I if m[i])
             for k in I] for j in I]

def residual(d,r,n,a,U,H,p,q,upper=False):
    # Pure diagnostic at s=0
    M=ref.forms(d,r,n,a,U,H)
    I=range(len(d))
    def element(j,k):
        low=p*M[j,k][0]+q*M[j,k][1]
        if not upper:return low
        norm=int(j==k)*d[j]*(p*ref.A+899*q*r[j])-p*U[j,k]-q*H[j,k]
        return 282*norm-low
    B=projection(d,r,n,a,U,H,p,q,upper)
    return [[element(j,k)-B[j][k] for k in I] for j in I]

def check(name,d,r,n,a,U,H):
    M=ref.forms(d,r,n,a,U,H)
    I=range(len(d))
    for upper in [False,True]:
        for p,q in [(1,0),(-min(r),1),(max(r),-1)]:
            D=residual(d,r,n,a,U,H,p,q,upper)
            assert all(sum(row)==0 and sum(v*w for v,w in zip(row,r))==0 for row in D)
            if not upper:assert all(sum(v*w**2 for v,w in zip(row,r))==0 for row in D)
            nulls=[m for m in range(6) if all(sum(v*w**m for v,w in zip(row,r))==0 for row in D)]
            P=ref.pivots(D)
            if name!='Control':assert P>0
            print(name,"upper" if upper else "lower","q =",q, "pivots",P,"nulls",nulls)
    return M
if __name__=='__main__':
    ref.check=check
    ref.control()
    ref.saddle()
    ref.ising()
