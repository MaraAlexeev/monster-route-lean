"""Double-weighted shared path contraction. Include radial input and output blocks at index 0."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from contextlib import redirect_stdout
import io
import runpy
import sys

def double(d, r, n, U, H, H2, i, j):
    """d,r start with radial 1,a. U,H,H2 permit indexing with [i,j]."""
    a,b,c=r[0],r[i],r[j]
    def g(t):
        return Q(185,9)*t*t+Q(10,3)*(a*t+t*t)
    return (Q(178,3)*H2[i,j]+(Q(23,3)*(b+c)-22*a)*H[i,j]
            +(Q(101,3)*b*c+4*a*(b+c)-18*(b*b+c*c)+Q(10,3)*n)*U[i,j]
            +Q(185,9)*(2*b*b+a*b)*(i==j)*d[i]
            +(i==0)*d[j]*g(c)+(j==0)*d[i]*g(b))

def check_trees():
    """Compare against the fifth-trace RHS on small cubics, without imposing trace laws."""
    for scale in (2,3):
        parts=[[0],[1,2],[3],[4,5]]
        d=list(map(len,parts))
        r=[7,-2,0,3]
        n=scale**2
        indices=range(sum(d))
        radii=[z for z,k in zip(r,d) for _ in range(k)]
        def f(i,j,k):
            u,v,w=sorted([i,j,k])
            if u==0:return Q(radii[v]*(v==w),scale)
            return Q((5*u-2*v+3*w+scale)%13-6)
        def dot(v,w):return sum(a*b for a,b in zip(v,w))
        def mul(v,w):
            out=[Q(0) for i in indices]
            for i,t in enumerate(v):
                if not t:continue
                for j,y in enumerate(w):
                    if y:
                        for k in indices:out[k]+=t*y*f(i,j,k)
            return out
        def tree(a,b,c,d,e):return dot(mul(mul(a,b),c),mul(d,e))
        def metric(a,b,c,d,e):return dot(a,b)*dot(c,mul(d,e))
        def term(a,b,c,d,e):
            return (Q(89,3)*tree(a,b,c,d,e)+4*tree(a,d,c,b,e)-22*tree(a,e,c,b,d)
                   +Q(185,9)*metric(a,b,c,d,e)+Q(10,3)*metric(a,c,b,d,e))
        x=[scale]+[0]*(sum(d)-1)
        E=[[int(i==j) for i in indices] for j in indices]
        for i,j in product(range(len(parts)),repeat=2):
            total=0
            U,H,H2=[{(i,j):0} for k in range(3)]
            for p,q in product(parts[i],parts[j]):
                u,v=E[p],E[q]
                z=mul(u,v)
                word=[x,z,x,u,v]
                total+=sum(term(*(word[l:]+word[:l])) for l in range(5))
                for h,M in enumerate([U,H,H2]):
                    M[i,j]+=sum(t*t*w**h for t,w in zip(z,radii))
            assert total==double(d,r,n,U,H,H2,i,j)
    print("Cyclic fifth-trace expansion agrees on 32 small block pairs, including radial blocks.")

def check_array():
    """Independently contract over one block by the fourth trace and check both radial limits."""
    root=Path(__file__).resolve().parents[1]/'array'
    sys.path.insert(0,str(root))
    with redirect_stdout(io.StringIO()):
        data=runpy.run_path(str(root/'verify.py'))
    d,r,n,a,W=[data[k] for k in ['d','r','n','a','W']]
    d,r=[1]+d,[a]+r
    I=range(len(d))
    def mass(i,j,k):
        p,q,t=sorted([i,j,k])
        if p:return W[p-1,q-1,t-1]
        return (q==t)*d[t]*r[t]**2/n
    U,H,H2=[{(i,j):sum(r[k]**h*mass(i,j,k) for k in I) for i,j in product(I,repeat=2)}
            for h in range(3)]
    A=Q(13858,3)
    T={(i,j):double(d,r,n,U,H,H2,i,j) for i,j in product(I,repeat=2)}
    assert all(T[i,j]==T[j,i] for i,j in product(I,repeat=2))
    for i in I:
        b=r[i]
        fourth=sum(r[j]*(Q(496,3)*(r[j]*U[i,j]+H[i,j])-116*b*U[i,j]) for j in I)
        fourth+=Q(965,9)*d[i]*b*(b+a)+Q(40,3)*(i==0)*n*A
        assert sum(T[i,j] for j in I)==fourth
        if i:
            assert T[i,0]==b/n*sum(r[j]*r[k]**2*mass(i,j,k) for j,k in product(I,repeat=2))
        else:
            assert T[0,0]==a/n**2*sum(y*x**5 for x,y in zip(r,d))
    print("All 15 block sums and all radial entries agree on the exact array.")

if __name__=='__main__':
    check_trees()
    check_array()
