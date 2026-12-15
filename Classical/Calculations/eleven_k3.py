# SPDX-License-Identifier: Apache-2.0
"""Necessary conditions on cubic and quartic differentials of a K3 double cover, over F_1009."""
import numpy as np

p = 1009
points = [(844,668),(9,595),(154,727),(29,967),(558,742),(33,148),(692,650),(732,739)]
print(points,flush=True)

def echelon(matrix):
    M = np.array(matrix,dtype=np.int64) % p
    pivots = []
    for n in range(M.shape[1]):
        i = len(pivots)
        support = np.flatnonzero(M[i:, n] % p)
        if not len(support): continue
        j = i+support[0]
        M[[i,j],:] = M[[j,i],:]
        M[i] = M[i] * pow(int(M[i,n]), -1, p) % p
        tail = M[i+1:, n:]
        tail -= (tail[:,0:1] % p) * M[i:i+1, n:]
        pivots.append(n)
    return M[:len(pivots)] % p,pivots

def ker(matrix):
    M,piv = echelon(matrix)
    k = [i for i in range(M.shape[1]) if i not in piv]
    A = np.identity(M.shape[1],dtype=np.int64)[:,k]
    for x,row in reversed(list(zip(piv,M))):
        A[x] = (-row@A)%p
    assert np.all(np.asarray(matrix)@A%p == 0)
    return A

def powers(d):
    return [(a,t-a) for t in range(d+1) for a in range(t+1)]

def eval_form(mons,x,y,dx=0,dy=0):
    return np.array([(i if dx else 1)*(j if dy else 1)*pow(x,max(0,i-dx),p)*pow(y,max(0,j-dy),p)%p for i,j in mons])

sextics = powers(6)
K = ker([eval_form(sextics,x,y,i,j) for x,y in points for i,j in powers(1)])
assert K.shape[1] == 4
f = (K@np.array([3,37,23,7]))%p
print('sextic coefficients',f,flush=True)
q = np.arange(p,dtype=np.int64)
Y = np.array([q**j % p for j in range(7)])
X = Y.copy()
F = np.zeros((7,7),dtype=np.int64)
for (a,b),c in zip(sextics,f): F[a,b] = c
smooth=[]
def row(q,i):
    return np.array([(1 if i==0 else a if i==1 else a*(a-1))*pow(q,max(0,a-i),p)%p for a in range(7)],dtype=np.int64)
for x in range(p):
    for y in np.flatnonzero((X[:,x]@F%p)@Y%p==0):
        y = int(y)
        fx,fy,fxx,fxy = (int(row(x,i)@F@row(y,j)%p) for i,j in [(1,0),(0,1),(2,0),(1,1)])
        if fx:
            smooth.append((x,y,fx,fy,fxx,fxy))
print('affine smooth samples',len(smooth),flush=True)

def basis(d,degree=3):
    for r in range(degree+1):
        for a,b in powers(d-2*degree):
            if r and a+b<d-2*degree: continue
            for j in range(degree+1-r):
                yield [a,b,degree-j-r,j,r]

def blown(d,xx,yy,e,degree=3):
    # Write each cubic in dt and t*ds for x=xx+t and y=yy+s*t.
    S = e+degree
    s = np.arange(S,dtype=np.int64)[:,None,None]
    def mul(A,u,v):
        out = A*u
        out[:,1:,:] += A[:,:-1,:]*v
        return out%p
    def shift(A):
        out = np.zeros_like(A)
        out[:,:,1:] = A[:,:,:-1]
        return out
    # shape slopes, number of ds, t-degree before including t^k from k copies of ds
    h = np.zeros((S,degree+1,e),dtype=np.int64)
    h[:,0,0] = 1
    powers_cache = {(0,0):h}
    for a,b in powers(d-2*degree):
        if a:
            A = powers_cache[(a-1,b)]
            powers_cache[(a,b)] = (A*xx + shift(A))%p
        elif b:
            A = powers_cache[(a,b-1)]
            powers_cache[(a,b)] = (A*yy + shift(A)*s)%p
    for a,b,i,j,r in basis(d,degree):
        A = powers_cache[(a,b)]
        # dx = dt. dy = s*dt + t*ds. x*dy-y*dx = (xx*s-yy)*dt + (xx+t)*t*ds.
        for z in range(j): A=mul(A,s,1)
        for z in range(r):
            B = mul(A,(xx*s-yy)%p,xx)
            B[:,1:,:] += shift(A[:,:-1,:])
            A = B%p
        yield np.hstack([A[:,k,:e-k] for k in range(degree+1)]).reshape(-1)

def branch(d,anti,degree=3):
    x,y,fx,fy,fxx,fxy = [np.array(arr)[:,None] for arr in zip(*smooth[:180])]
    # Evaluate on vector v=(-fy,fx) + z*(1,0), retaining z^0,z^1,(z^2).
    # Keep the x-derivative as well, differentiating v, at constant z.
    def mul(A,B,u,v,du,dv):
        C = A*u
        D = B*u + A*du
        C[:,1:] += A[:,:-1]*v
        D[:,1:] += B[:,:-1]*v + A[:,:-1]*dv
        return C%p,D%p
    for a,b,i,j,r in basis(d,degree):
        A=np.zeros((len(x),degree),dtype=np.int64)
        A[:,0:1]=1
        B=A*0
        for z in range(a): A,B=mul(A,B,x,0,1,0)
        for z in range(b): A,B=mul(A,B,y,0,0,0)
        for z in range(i): A,B=mul(A,B,-fy,1,-fxy,0)
        for z in range(j): A,B=mul(A,B,fx,0,fxx,0)
        for z in range(r): A,B=mul(A,B,x*fx+y*fy,-y,fx+x*fxx+y*fxy,0)
        if degree==4 and not anti:
            yield np.hstack([A,B[:,:2]]).reshape(-1)
        elif anti:
            yield np.hstack([A[:,:3],B[:,0:1]]).reshape(-1)
        else:
            yield A[:,:2].reshape(-1)

for anti in range(2):
    d = 18+3*anti
    n = len(list(basis(d)))
    assert n==2*(d-1)*(d-5)
    print('anti',anti,'degree',d,'ambient dimension',n,flush=True)
    Z = np.identity(n,dtype=np.int64)
    for idx,(x,y) in enumerate(points):
        A = np.stack(list(blown(d,x,y,(6 if idx<6 else 4)+anti)),axis=1)
        Z = (Z@ker((A@Z)%p))%p
        print(Z.shape[1],end=' ',flush=True)
    A = np.stack(list(branch(d,anti)),axis=1)
    Z = (Z@ker((A@Z)%p))%p
    print('after branch',Z.shape,flush=True)
    assert Z.shape[1] == 3
    if not anti: Zero=Z.copy()
    else: One=Z.copy()

def curve(d,orders):
    return ker([eval_form(powers(d),x,y,i,j) for (x,y),k in zip(points,orders) for i,j in powers(k-1)])

pos=curve(6,[2]*6+[1]*2)
neg=curve(3,[1]*6+[0]*2)
assert pos.shape==(28,8) and neg.shape==(10,4)
print('linear system',pos.shape,neg.shape)
def jets(pt):
    x,y,w=pt
    result=[]
    for i,j in powers(1):
        dw = 0 if i+j==0 else int(eval_form(sextics,x,y,i,j)@f)*pow(2*w,-1,p)%p
        result.append(np.hstack([eval_form(powers(6),x,y,i,j)@pos,
                                 (w*eval_form(powers(3),x,y,i,j) + dw*eval_form(powers(3),x,y)) @neg])%p)
    return np.array(result)[[0,2,1],:]

def eval_cubic(pt,grad):
    x,y,w=pt
    v,u = map(int,grad)
    u,v = -w*u%p,w*v%p
    def part(d,L,scalar):
        return (np.array([pow(x,a,p)*pow(y,b,p)%p*pow(u,i,p)%p*pow(v,j,p)%p*pow(x*v-y*u,r,p)%p for a,b,i,j,r in basis(d)])@L%p)*scalar%p
    return np.hstack([part(18,Zero,pow(w,-2,p)),part(21,One,pow(w,-3,p))])

fixed = [(224,729,345),(28,931,459),(212,451,343),(953,668,304),
         (913,463,375),(570,665,107),(12,367,336),(526,413,434)]
xx = [(608,385,416),(545,353,169),(688,814,385),(714,921,213),(787,1001,279)]
yy = [(109,848,26),(686,446,289),(501,456,282),(68,955,247),(329,33,6)]
for x,y,w in fixed+xx+yy:
    assert w and w*w%p == int(eval_form(sextics,x,y)@f)%p
U=ker([jets(pt)[0] for pt in fixed])
assert U.shape==(12,4)
N=len(xx)
M=[]
for i,X0 in enumerate(xx):
    Jx=jets(X0)@U%p
    for j,Y0 in enumerate(yy):
        Jy=jets(Y0)@U%p
        pencil=ker([Jx[0],Jy[0]])
        assert pencil.shape==(4,2)
        for k in range(4):
            D=pencil@np.array([1,k])%p
            line=np.zeros(12*N,dtype=np.int64)
            line[6*i:6*i+6]=eval_cubic(Y0,Jy[1:]@D%p)
            line[6*(N+j):6*(N+j+1)]=-eval_cubic(X0,Jx[1:]@D%p)
            M.append(line)
assert np.shape(M)==(100,60) and ker(M).shape==(60,0)
print('The 100 by 60 matrix has rank 60.')

# The quartic check uses the same special surface.
for anti in range(2):
    d=24-3*anti
    n=len(list(basis(d,4)))
    assert n==5*(d-2)*(d-7)//2
    print('quartic anti',anti,'degree',d,'ambient dimension',n,flush=True)
    Z=np.identity(n,dtype=np.int64)
    for idx,(x,y) in enumerate(points):
        A=np.stack(list(blown(d,x,y,(8 if idx<6 else 6)-anti,4)),axis=1)
        Z=(Z@ker((A@Z)%p))%p
        print(Z.shape[1],end=' ',flush=True)
    A=np.stack(list(branch(d,anti,4)),axis=1)
    Z=(Z@ker((A@Z)%p))%p
    print('after branch',Z.shape,flush=True)
    assert Z.shape[1]==0
