"""Weight K(P) itself and remove the known diagonal blocks."""
from projection import ref, Q, product

def path(d,r,n,a,U,H,p,q,V=None,J=None):
    I=range(len(d))
    def entry(j,k):
        b,t=r[j],r[k]
        D=d[j]*d[k]
        e=(j==k)*d[j]
        v=b*t*D/n if V is None else V[j,k]
        l=a*b*t*D/n if J is None else J[j,k]
        u,h=U[j,k],H[j,k]
        tr4=Q(148,3)*u+Q(496,3)*v+Q(965,9)*D+Q(1085,9)*e
        tr5=Q(47,3)*(b+t)*u-18*h+Q(23,3)*(b+t)*v+Q(89,3)*l+Q(185,9)*(b+t)*D+Q(275,9)*b*e
        proj=sum((p+q*r[i])*U[i,j]*U[i,k]/d[i] for i in I)
        return p*tr4+q*tr5-(p+q*a)*b*t*v/n-proj
    return [[entry(j,k) for k in I] for j in I]

def check(name,d,r,n,a,U,H):
    I=range(len(d))
    for p,q in [(1,0),(-min(r),1),(max(r),-1)]:
        D=path(d,r,n,a,U,H,p,q)
        nulls=[m for m in range(6) if all(sum(v*w**m for v,w in zip(row,r))==0 for row in D)]
        P=ref.pivots(D)
        print(name,"q =",q, "pivots",P,"nulls",nulls)
        if name!='Control':assert P>0
    return ref.forms(d,r,n,a,U,H)
if __name__=='__main__':
    ref.check=check
    ref.control()
    ref.saddle()
    ref.ising()
