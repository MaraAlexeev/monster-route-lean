# SPDX-License-Identifier: Apache-2.0
"""Checks on abstract real cubics. Run locally with python3 -B sixth_from_ranks.py."""
from itertools import permutations, product
from fractions import Fraction as Q
from higher_graphs import close, calibrate, fold, cycle
import independent_hexagon as ih
from check_axes import solve
d=196883
A=13858
dims=[1,d,21296876,842609326,18538750076,19360062527]
names=['1','P','R','G','F','Z']
assert sum(dims)==d*d

def layers(js):
    # Start wires at (0,1,2). Each step acts on the two
    # positions other than j by the scaled pair operator K.
    g=[]
    w=[0,1,2]
    for i,j in enumerate(js):
        a,b=[x for x in range(3) if x!=j]
        u=3+2*i
        v=u+1
        g.extend([(w[a],u),(w[b],v),(u,v)])
        w[a],w[b]=u,v
    return g,w

def traces(j):
    total=0
    for tail in product(range(3),repeat=j-1):
        g,w=layers((0,)+tail)
        total+=sum(close(g+list(zip(w,p))) for p in permutations(range(3)))
    return Q(total,6*3**(j-1))

def weights(j):
    # tr(R X T^j X*) against I,tau,J,M,K,Ktau on P tensor P
    vals=[0]*6
    for js in product(range(3),repeat=j):
        g,w=layers(js)
        for p in permutations(range(3)):
            # use ordered pair fused index then single index
            a,b,c,e=30,p[2],31,w[2]
            h=g+[(a,p[0]),(a,p[1]),(c,w[0]),(c,w[1])]
            x,y=32,33
            for i,gg in enumerate([[(a,c),(b,e)],[(a,e),(b,c)],[(a,b),(c,e)],
                    [(a,x),(b,x),(c,y),(e,y),(x,y)],
                    [(a,x),(c,x),(b,y),(e,y),(x,y)],
                    [(a,x),(e,x),(b,y),(c,y),(x,y)]]):
                vals[i]+=close(h+gg)
    return split([Q(v,6*3**j) for v in vals])

def split(vals):
    I,t,J,M,k,l=vals
    S,W=(I+t)/2,(I-t)/2
    u,v=J/d,M/A
    r=((k-l)/2+W)/846
    z=((k+l)/2+7*S-(A+7)*u-(2697+7)*v)/162
    return [val/dim for val,dim in zip([u,v,r,z,S-u-v-z,W-r],dims)]

from math import factorial
n=Q(47,64)
b=Q(23,4)
S=[0,1,3,4]
ke=[13858,2697,845,155,-7,-1]
m4=[Q(269,58275800174592)*9,Q(367,796435935719424)*3]
m5=[Q(15,2365173384863744)*9,Q(401,624405773604028416)*3]
m6=[Q(775211,27632239893345101414400)*27,Q(537763,71931545119184073523200)*9,
    Q(43457,20140832633371540586496)*9,Q(1451,2179743791490426470400)*3,
    Q(229,2664131300710521241600)*3,Q(2221,83920135972381419110400)]
e4=[(m4[0]*(2+d*(r==0))+m4[1]*(2*ke[r]+A*(r==1)))/3 if r in S else Q(0) for r in range(6)]
roots=[-7,41,73,119]

def attach(graph,ports,offset=50):
    def label(v):return ports[-1-v] if v<0 else v+offset
    return [(label(a),label(b)) for a,b in graph]

def form(k,base,ports):
    # Use the completely symmetric moment on the open slots.
    ans=0
    for c,g in zip(m5 if k==5 else m6,ih.quintic if k==5 else ih.sextic):
        ans+=c*sum(close(base+attach(g,p)) for p in permutations(ports))
    return ans/factorial(k)

def sq(k):
    total=0
    for c,g in zip(m5 if k==5 else m6,ih.quintic if k==5 else ih.sextic):
        ports=list(range(10,10+k))
        total+=c*form(k,attach(g,ports,30),ports)
    return total

def pair_graphs(a,b,c,e):
    x,y=40,41
    return [[(a,c),(b,e)],[(a,e),(b,c)],[(a,b),(c,e)],
            [(a,x),(b,x),(c,y),(e,y),(x,y)],
            [(a,x),(c,x),(b,y),(e,y),(x,y)],
            [(a,x),(e,x),(b,y),(c,y),(x,y)]]

def branch(h,start):
    # three external slots start,...,start+2, fuse first two after T^h
    g,w=layers(h)
    g=[(i+start,j+start) for i,j in g]
    g+=[(x+start, start+8) for x in w[:2]]
    return g,start+8,w[2]+start

def mixed(k,i,j=0):
    # tr(P_r X T^i M6 T^j X*) or tr(P_r X T^i M5)
    vals=[0]*6
    for u in product(range(3),repeat=i):
        for v in product(range(3),repeat=j):
            g,a,b0=branch(u,0)
            h,c,e=branch(v,10) if k==6 else ([],10,11)
            for z,q in enumerate(pair_graphs(a,b0,c,e)):
                val=form(k,g+h+q,[0,1,2]+list(range(10,10+k-3)))
                vals[z]+=val
    return split([v/3**(i+j) for v in vals])

def tm(j):
    a=0
    for tail in product(range(3),repeat=max(0,j-1)):
        g,w=layers((0,)+tail if j else ())
        a+=form(6,g,list(range(3))+w)
    return a/3**max(0,j-1)

def matmul(x,y):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*y)] for row in x]

def inv(x):
    return [solve(x,[int(j==i) for i in range(len(x))]) for j in range(len(x))]

def tr(x):return sum(r[i] for i,r in enumerate(x))

def contract(c,w):
    return sum(x*y for x,y in zip(c,w))

def check():
    ts=[Q(d*(d+1)*(d+2),6)]+[traces(j) for j in range(1,8)]
    gs=[weights(j) for j in range(5)]
    z5=[mixed(5,i) for i in range(2)]
    t6=[tm(i) for i in range(4)]
    z6={(i,j):mixed(6,i,j) for i,j in [(0,0),(0,1),(1,1)]}
    y5=sq(5)
    y6=sq(6)
    assert t6[0] == n**3
    assert e4[0] == n*n/d and e4[1] == b*b*n/(d*A)
    assert all((v > 0) == (r in S) for r,v in enumerate(e4))
    print('tr M6 T^j',*t6,flush=True)
    print('M4 on each pair space',*e4,flush=True)
    for r,u in enumerate(zip(*gs)):
        rank=1 if u[0]*u[2]==u[1]**2 else 2
        assert u[0]>0 and u[0]*u[2]>=u[1]**2
        H=[list(u[i:i+rank]) for i in range(rank)]
        c=solve(H,u[rank:2*rank])
        print(names[r],rank,*c,'moments',*u,flush=True)
        for i in range(5-rank): assert contract(c,u[i:i+rank])==u[i+rank]
        trac=[1] if rank==1 else [2,c[1]]
        while len(trac)<8: trac.append(contract(c,trac[-rank:]))
        ts=[x-dims[r]*y for x,y in zip(ts,trac)]
        # Restrict M5 and M6 to this copy, using a nonorthogonal basis.
        v=[z5[i][r] for i in range(rank)]
        coeff=solve(H,v)
        y5-=dims[r]*contract(v,coeff)
        L=[[z6[min(i,j),max(i,j)][r] for j in range(rank)] for i in range(rank)]
        assert all(L[i][j]*e4[r]==v[i]*v[j] for i in range(rank) for j in range(rank))
        if e4[r]==0:assert not any(any(row) for row in L)
        else:assert e4[r]>0
        assert v[0]==b*e4[r]
        print('  projected M5',*v,'projected M6',*(x for row in L for x in row),flush=True)
        D=matmul(inv(H),L)
        y6-=dims[r]*tr(matmul(D,D))
        T=[[c[0]]] if rank==1 else [[0,c[0]],[1,c[1]]]
        for i in range(4):
            t6[i]-=dims[r]*tr(D)
            D=matmul(T,D)
    assert not y5
    print('M5 squared residual', y5, flush=True)
    print('H',*ts)
    B=[[x**k for x in roots] for k in range(4)]
    sizes=solve(B,ts[:4])
    assert sizes==[1109944460516150,125510727015275,36173193327999,293553734298]
    for j in range(8): assert ts[j]==sum(a*x**j for a,x in zip(sizes,roots))
    eig=[a/m for a,m in zip(solve(B,t6),sizes)]
    print('high M6',*eig)
    assert all(v>=0 for v in eig)
    y6-=sum(a*x*x for a,x in zip(sizes,eig))
    assert not y6
    print('M6 squared residual', y6, flush=True)
    final=sum(dims[r] for r in S)+sum(a for a,x in zip(sizes,eig) if x)
    assert final==1146137035400435
    print('Final rank',final)

def prepare():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    h=calibrate(14)
    assert h[0]==157036919740266730200321584 and h[2]==54
    print('Heawood overlap',h,flush=True)

if __name__=='__main__':
    prepare()
    check()
