"""Reviewer 2. Exact checks of the signed contraction. Standard library, no skew.py."""
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
import sys, runpy

if not __debug__:
    raise RuntimeError("Please enable assertions.")
base=Path(__file__).resolve().parents[2]/'Cubic'
A=Q(13858,3)
N=196883

def direct():
    """Test trace rearrangements *before* invoking any trace laws."""
    n=5
    I=range(n)
    s=[10, 2, 2, -3, 1] # x = first unit vector
    mask=[0, 1, 1, -2, 3]
    def f(i,j,k):
        u,v,w=sorted([i,j,k])
        return s[v]*(v==w) if u==0 else (3*u+5*v+7*w)%11-5
    F=[[[f(i,j,k) for k in I] for j in I] for i in I]
    def mul(T,V):
        return [[sum(a*b for a,b in zip(row,col)) for col in zip(*V)] for row in T]
    def tr(T,D):
        return sum(T[i][i]*D[i] for i in I)
    def inner(T,V):
        return sum(T[i][j]*V[i][j] for i,j in product(I,repeat=2))
    C=[[[f(i,j,k)*(mask[j]-mask[k]) for k in I] for j in I] for i in I]
    assert inner(C[0],C[0])==0
    for D in [[1]*n,s,[max(s[1:])-x for x in s]]:
        left=sum(D[i]*inner(C[i],mul(mul(F[l],C[i]),F[l])) for i,l in product(I,repeat=2))
        left0=sum(D[i]*inner(C[i],C[i]) for i in I)
        right=right0=0
        for u,v in product(I,repeat=2):
            Z=[[sum(f(l,u,v)*f(l,i,j) for l in I) for j in I] for i in I]
            pair=mul(F[u],F[v])
            right+=mask[u]*mask[v]*(tr(mul(mul(F[u],Z),F[v]),D)-tr(mul(pair,pair),D))
            right0+=mask[u]*(mask[u]-mask[v])*sum(D[i]*f(i,u,v)**2 for i in I)
        assert left==2*right and left0==2*right0
    # Check the proposed path couplings without using any trace law.
    parts=[[0],[1,2],[3],[4]]
    B=range(len(parts))
    R,S={},{}
    for a,b,j,k in product(B,repeat=4):
        R[a,b,j,k]=sum(f(u,v,x)*f(u,w,x)*f(t,w,y)*f(t,v,y) for u,t,v,w,x,y in
                      product(parts[a],parts[b],parts[j],parts[k],I,I))
        S[a,b,j,k]=sum(f(u,v,x)*f(t,w,x)*f(u,w,y)*f(t,v,y) for u,t,v,w,x,y in
                      product(parts[a],parts[b],parts[j],parts[k],I,I))
    assert all(S[a,b,j,k]==S[j,k,a,b] for a,b,j,k in product(B,repeat=4))
    assert all(R[a,b,j,k]==sum(sum(f(u,v,x)*f(u,w,x) for u,x in product(parts[a],I))*
                                sum(f(t,v,y)*f(t,w,y) for t,y in product(parts[b],I))
                                for v,w in product(parts[j],parts[k]))
               for a,b,j,k in product(B,repeat=4))
    # Two complementary weighted sums of the signed paths.
    for a,j in product(B,repeat=2):
        for D,E in product([[1]*n,s],repeat=2):
            lhs=sum(D[parts[b][0]]*E[parts[k][0]]*S[a,b,j,k] for b,k in product(B,repeat=2))
            rhs=0
            for u,w in product(parts[a],parts[j]):
                Z=[[sum(f(l,u,w)*f(l,i,t) for l in I)*E[t] for t in I] for i in I]
                rhs+=tr(mul(mul(Z,F[u]),F[w]),D)
            assert lhs==rhs
    print("Direct commutator and intermediate path contractions passed")

def forms(d,r,n,a,U,H):
    # Blocks of (K + I/3) with weight 1 then weight X. Square sums transverse zero.
    def term(j,k):
        b,c=r[j],r[k]
        u,h=U[j,k],H[j,k]
        D=d[j]*d[k]
        e=int(j==k)*d[j]
        v=b*c*D/n
        L=568*u+116*v+Q(3976,3)*e-Q(40,3)*D
        T=124*((b+c)*u-h)+18*(b+c)*v-4*a*v+248*b*e-Q(10,3)*(b+c)*D
        return L,T
    I=range(len(d))
    return {(j,k):term(j,k) for j,k in product(I,repeat=2)}

def read_W(d,r,n,a,W):
    I=range(len(d))
    U,H={},{}
    for j,k in product(I,repeat=2):
        rad=int(j==k)*d[j]*r[j]**2/n
        U[j,k]=rad+sum(W[j,k,i] for i in I)
        H[j,k]=a*rad+sum(W[j,k,i]*r[i] for i in I)
    return U,H

def pivots(M):
    S=[row[:] for row in M]
    n=len(S)
    assert all(S[j][k]==S[k][j] for j,k in product(range(n),repeat=2))
    for i in range(n):
        if S[i][i]<0:
            return -(i+1)
        if S[i][i]==0:
            assert all(S[i][j]==0 for j in range(i,n))
        else:
            for j in range(i+1,n):
                z=S[j][i]/S[i][i]
                for k in range(i,n):
                    S[j][k]-=z*S[i][k]
    return 1

def check(name,d,r,n,a,U,H):
    I=range(len(d))
    M=forms(d,r,n,a,U,H)
    for p,q in [(1,0),(-min(r),1),(max(r),-1)]:
        S=[[p*M[j,k][0]+q*M[j,k][1] for k in I] for j in I]
        norms=[[int(j==k)*d[j]*(p*A+899*q*r[j])-p*U[j,k]-q*H[j,k] for k in I] for j in I]
        assert pivots([[282*norms[j][k]-S[j][k] for k in I] for j in I])==1
        # Constant transverse mask reduces to the radial projector.
        assert sum(map(sum,S))==sum(d[i]*(p+q*r[i])*r[i]**2/n*
                  (Q(1,3)+(a*r[i]-r[i]**2)/n) for i in I)
        result=pivots(S)
        if name=='Control':
            assert result=={0:1,1:-3,-1:-11}[q]
        else:
            assert result==1
        print(name,'weight',p,q,'PSD' if result==1 else 'negative pivot '+str(-result))
    return M

def control():
    folder=base/'control'
    sys.path.insert(0,str(folder))
    sys.argv=[str(folder/'check.py'),'--global']
    data=runpy.run_path(sys.argv[0])
    d,r,n,a,W=[data[z] for z in ['d','r','n','a','W']]
    U,H=read_W(d,r,n,a,W)
    M=check('Control',d,r,n,a,U,H)
    i=2
    u=U[i,i]
    b=r[i]
    p=-min(r)
    L=p*M[i,i][0]+M[i,i][1]
    ell=Q(-7,3)
    upper=A/(899-ell)*(u-ell*d[i]-(A-ell)*d[i]**2/N)-(b*d[i])**2/n
    assert 0<upper<18662 and -515179<L<-515178
    Lmax=L+(116*p+36*b-4*min(r))*upper
    assert Lmax < -268800
    print('Third block U, H', u,H[i,i])
    print('Zero transverse sum =',L,'square sum cap =',upper,'upper bound =',Lmax)
    # A certificate using coarse intervals only.
    assert 26439<u<26440 and 5927<H[i,i]<5929
    D=d[i]
    def coarse(u,h):
        val=Q(976,15)*u-124*h+Q(92,15)*Q(D**2,825)+Q(704,5)*D-Q(14,9)*D**2
        cap=A/(899-ell)*(u-ell*D-(A-ell)*D**2/N)-Q(D**2,825)
        return val+Q(66,5)*cap
    assert coarse(u,H[i,i])==Lmax
    assert coarse(26440,5927)<-268600

def saddle():
    sys.path.insert(0,str(base/'global'))
    import plane_exact as six
    rows=six.setup()
    for t in ((1,2,2),(1,2,5),(1,5,5),(2,3,3),(2,4,5),(2,5,5),(3,5,5)):
        rows.append([Q(t==s) for s in six.ts]+[Q(0)])
    B=six.solve(rows)
    assert len(B)==len(six.ts)
    w=[Q(0)]*len(B)
    for i,z in reversed(list(B.items())):
        w[i]=z[-1]-sum(u*v for u,v in zip(w,z))
    assert min(w)==0 and w[-1]==528
    W={indices:Q(0) for indices in product(range(6),repeat=3)}
    for t,v in zip(six.ts,w):
        for key in permutations(t):
            W[key]=v
    values=(six.d,six.r,six.n,six.a)
    check('Six-level saddle',*values,*read_W(*values,W))

def ising():
    import mixed_maximum as mm
    n=mm.n=Q(47,192)
    a=mm.b=Q(23,12)
    r=[-Q(1,24),Q(1,48),Q(11,24)]
    d=[96255,96256,4371]
    I=range(3)
    U,H={},{}
    for j in I:
        B=dict(zip(mm.powers,mm.rhs(r[j])))
        for k in I:
            lag=mm.lagrange(r,r[k])
            radial=(j==k)*r[j]**2/n
            U[j,k]=d[j]*(radial+sum(lag[i]*B[i,0] for i in I))
            H[j,k]=d[j]*(a*radial+sum(lag[i]*B[max(i,1),min(i,1)] for i in I))
    check('Ising',d,r,n,a,U,H)

if __name__ == "__main__":
    direct()
    control()
    saddle()
    ising()
