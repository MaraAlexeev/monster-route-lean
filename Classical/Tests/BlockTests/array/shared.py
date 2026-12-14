"""Complete shared intermediate Gram constraints over the rationals.
The prescribed matrices are auxiliary data, not a realization of the cubic.
Run after verify.py or directly. No external dependencies.
"""
from verify import *
from double import double
from itertools import product
from functools import lru_cache
# All labels from here include the radial label 0.
dd,rr=[1]+d,[a]+r
I=range(1,15)
J=range(15)
def mass(i,j,k):
    x,y,z=sorted([i,j,k])
    if x==0:return (y==z)*dd[z]*rr[z]**2/n
    return W[i-1,j-1,k-1]
u,h,h2=[{(i,j):sum(rr[k]**l*mass(i,j,k) for k in J)
         for i,j in product(J,repeat=2)} for l in range(3)]
def signed_radial(i,j,k,l):
    if i*j>0:i,j,k,l=k,l,i,j
    assert i*j==0
    return rr[k]*rr[l]*mass(k,l,i+j)/n
# Opposite pairs S_ij;kl, and adjacent pairs S_ik;jl. Contract k,l with 1,r.
def targets(i,j):
    b,c=rr[i],rr[j]
    D=dd[i]*dd[j]
    e=dd[i]*int(i==j)
    v=D*b*c/n
    m=u[i,j]
    z=h[i,j]
    g=Q(992,3)*m-116*v+Q(1930,9)*e+Q(40,3)*D
    ph=Q(124,3)*(b+c)*m+Q(23,3)*z-18*(b+c)*v+4*a*v+Q(10,3)*(b+c)*D+65*b*e
    if not i*j:
        # tr(X F_0 F_j F_0 F_j) since F_0=X/sqrt(n)
        ph=sum(rr[k]**2*rr[l]*mass(i+j,k,l) for k,l in product(J,repeat=2))/n
    cross=Q(496,3)*(c*m+z)-116*b*m+Q(965,9)*b*e
    # metric g_14*g_23 and g_13*g_24 when one external slot is radial
    cross+=Q(965,9)*(j==0)*dd[i]*b+Q(40,3)*(i==0)*dd[j]*c
    return g,ph,899*m,cross,double(dd,rr,n,u,h,h2,i,j)
Tg={(i,j):targets(i,j) for i,j in product(J,repeat=2)}
def small(i,j):
    g,ph,k0,k1,k2=Tg[i,j]
    for k,l in [(0,t) for t in J]+[(t,0) for t in I]:
        z=signed_radial(i,j,k,l)
        g-=z
        ph-=rr[k]*z
        z=signed_radial(i,k,j,l)
        k0-=z
        k1-=rr[k]*z
        k2-=rr[k]*rr[l]*z
    return g,ph,k0,k1,k2
G={(i,j):small(i,j) for i,j in product(I,repeat=2)}
# Decompose each block indicator in the d-weighted metric into 1, r and orthogonal remainder.
s0,s1,s2=[sum(dd[i]*rr[i]**l for i in I) for l in range(3)]
det=s0*s2-s1*s1
al={i:dd[i]*(s2-s1*rr[i])/det for i in I}
be={i:dd[i]*(s0*rr[i]-s1)/det for i in I}
V={0:[Q(1)]*14,1:rr[1:]}
for i in I:V[i+1]=[int(i==j)-al[i]-be[i]*rr[j] for j in I]
@lru_cache(None)
def bil(z,i,j):
    return sum(V[i][k-1]*G[k,l][z]*V[j][l-1] for k,l in product(I,repeat=2))
@lru_cache(None)
def value(e,t,o,w):
    ans=[]
    if e==0 and t<2:ans.append(bil(t,o,w))
    if o==0 and w<2:ans.append(bil(w,e,t))
    if e<2 and o<2:
        if e==o:ans.append(bil(2+2*e,t,w))
        if e>o:ans.append(bil(3,t,w))
        if o>e:ans.append(bil(3,w,t))
    assert not ans or min(ans)==max(ans),(e,t,o,w,ans)
    return ans[0] if ans else 0
part={i:[(0,al[i]),(1,be[i]),(i+1,Q(1))] for i in I}
@lru_cache(None)
def completion(i,j,k,l):
    if not i*j*k*l:return signed_radial(i,j,k,l)
    out=0
    for (ix,x),(jx,y),(kx,z),(lx,w0) in product(part[i],part[j],part[k],part[l]):
        if (ix>1)+(jx>1)+(kx>1)+(lx>1)>2:continue
        r0=value(*sorted((ix,jx)),*sorted((kx,lx)))
        if r0:out+=x*y*z*w0*r0
    return out
def S(i,j,k,l):
    p1,p2=sorted((sorted((i,j)),sorted((k,l))))
    return completion(*p1,*p2)
def test_sums():
    for i,j in product(J,repeat=2):
        C0=[sum(S(i,j,k,l) for l in J) for k in J]
        C1=[sum(S(i,k,j,l) for l in J) for k in J]
        K2=sum(rr[k]*rr[l]*S(i,k,j,l) for k,l in product(J,repeat=2))
        out=sum(C0),sum(x*b for x,b in zip(rr,C0)),sum(C1),sum(x*b for x,b in zip(rr,C1)),K2
        assert out==Tg[i,j],(i,j,[(m,float(x-y)) for m,(x,y) in enumerate(zip(out,Tg[i,j])) if x!=y])
    print('All 1,125 signed contraction equalities passed, including radial terms.',flush=True)
if __name__=='__main__':test_sums()
res={1:path(d,r,n,a,U,H,max(r),-1),
     14:path(d,r,n,a,U,H,-min(r),1)}
@lru_cache(None)
def diagR(i,j,k):
    z=u[i,k]*u[j,k]/dd[k]
    if i*j and k in res:z+=res[k][i-1][j-1]/(max(r)-min(r))
    return z

def test_R():
    for k in J:
        mat=[[diagR(i,j,k) for j in J] for i in J]
        assert ref.pivots(mat)==1
        for j in J:
            assert sum(mat[j])==A*u[k,j]
            assert sum(t*b for t,b in zip(mat[j],rr))==899*rr[k]*u[k,j]
    print('All outer Gram and partial trace tests passed.',flush=True)
    for i,j in combinations_with_replacement(J,2):
        b,c=rr[i],rr[j]
        v0=b*c*dd[i]*dd[j]/n
        repeated=int(i==j)*dd[i]
        R0=[diagR(i,j,k) for k in J]
        assert min(R0)>0
        tr4=Q(148,3)*u[i,j]+Q(496,3)*v0+Q(965,9)*dd[i]*dd[j]+Q(1085,9)*repeated
        tr5=Q(47,3)*(b+c)*u[i,j]-18*h[i,j]+Q(23,3)*(b+c)*v0+Q(89,3)*a*v0+Q(185,9)*(b+c)*dd[i]*dd[j]+Q(275,9)*b*repeated
        if not i*j:tr5=sum(rr[k]**3*u[k,i+j] for k in J)/n
        assert sum(R0)==tr4
        assert sum(t*x for t,x in zip(rr,R0))==tr5
        for sign in (1,-1):
            Y=[[(k==l)*R0[k]+sign*S(i,j,k,l) for l in J] for k in J]
            # The radial cases have an exact kernel. For transverse inputs
            # certify strict positivity by exact elimination after rounding down.
            if i==0:assert ref.pivots(Y)==1
            else:
                m=[[Q(x*1000//1-15*int(k==l)) for l,x in enumerate(row)]
                   for k,row in enumerate(Y)]
                # Symmetric entrywise floor error has operator norm at most 15.
                assert ref.pivots(m)==1,(i,j,sign,ref.pivots(m))
                assert ref.pivots([[x-int(k==l) for l,x in enumerate(row)] for k,row in enumerate(m)])==1
    print('All R sums and 240 inner R ± S tests passed.', flush=True)
if __name__=='__main__':test_R()

if __name__ == '__main__':
    for j in (1,14):
        ratio=sum(dd[j]*res[j][i-1][i-1]/((max(r)-min(r))*u[j,i]**2) for i in I)
        assert ratio < Q(225,1000)
    print("Verified room for the positive diagonal realization.")
