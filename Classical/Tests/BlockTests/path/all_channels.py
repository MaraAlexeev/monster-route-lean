"""Symmetric analogue of the projected skew test."""
from projection import ref, Q, product
def sym(d,r,n,a,U,H,p,q,V=None,J=None,pr=Q(7,3)):
    I=range(len(d))
    A=ref.A
    c=899+pr
    m=[d[i]*(a*r[i]+r[i]**2+pr*n-2*c*r[i]**2/A) for i in I]
    C={(i,j):(r[j]-2*c*r[i]/A)*U[i,j]+H[i,j]+pr*(i==j)*d[i]*r[i] for i,j in product(I,repeat=2)}
    for i in I:
        assert m[i]*pr>=0
        if m[i]==0:assert all(C[i,j]==0 for j in I)
    def entry(j,k):
        b,t=r[j],r[k]
        D=d[j]*d[k]
        e=(j==k)*d[j]
        v=b*t*D/n if V is None else V[j,k]
        l=a*b*t*D/n if J is None else J[j,k]
        u,h=U[j,k],H[j,k]
        adj=p*899*u+q*(Q(496,3)*(b+t)*u-116*h+Q(40,3)*b*e)
        opp=p*(Q(992,3)*u-116*v+Q(1930,9)*e+Q(40,3)*D)
        opp+=q*(Q(124,3)*(b+t)*u+Q(23,3)*h-18*(b+t)*v+4*l+Q(10,3)*(b+t)*D+65*b*e)
        norm=pr*(e*(A*p+899*q*b)+p*u+q*h)
        radial=2*(p+q*a)*b*t*(u+pr*e)/n
        tr4=Q(148,3)*u+Q(496,3)*v+Q(965,9)*D+Q(1085,9)*e
        tr5=Q(47,3)*(b+t)*u-18*h+Q(23,3)*(b+t)*v+Q(89,3)*l+Q(185,9)*(b+t)*D+Q(275,9)*b*e
        slices=2*c/A*(p*tr4+q*tr5-(p+q*a)*b*t*v/n)
        scalar=2*(A+pr)/ref.N*(p*v+q*l-(p+q*a)*b*t*D/n)
        axes=sum((p+q*r[i])*C[i,j]*C[i,k]/m[i] for i in I if m[i])
        return (1 if pr>0 else -1)*(adj+opp+norm-radial-slices-scalar-axes)
    return [[entry(j,k) for k in I] for j in I]

def check(name,d,r,n,a,U,H):
    M=ref.forms(d,r,n,a,U,H)
    I=range(len(d))
    for shift in [Q(7,3),Q(-155,3)]:
      for p,q in [(1,0),(-min(r),1),(max(r),-1)]:
        D=sym(d,r,n,a,U,H,p,q,pr=shift)
        nulls=[m for m in range(5) if all(sum(v*w**m for v,w in zip(row,r))==0 for row in D)]
        P=ref.pivots(D)
        print(name,shift,"q =",q, "pivots",P,"nulls",nulls)
        if name!='Control':assert P>0
    return M
if __name__=='__main__':
    ref.check=check
    ref.control()
    ref.saddle()
    ref.ising()
