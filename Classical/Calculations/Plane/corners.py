# SPDX-License-Identifier: Apache-2.0
"""Check the visible corners from the signed-edge rule and line commutation.
Run with Plane on PYTHONPATH. No group package, random tests or large words.
"""
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np
import fromflag as f
from test_sign import kernel_octad, P, signs

start, stop = 552, 49128
assert all(label[1]=='octad' for label in f.short[start:stop])
identity = np.arange(len(f.short))
U = [identity]
sg = [np.ones_like(identity)]
for j in range(13):
    sg.append(sg[-1]*f.sign[U[-1]])
    U.append(f.perm[U[-1]])
assert np.array_equal(U[-1],identity) and np.all(sg[-1]==1)
K=kernel_octad()
J=np.array([(-1)**((k.bit_count()+1)//2) for k in range(64)])
assert np.array_equal(K.T,J[:,None]*K*J[None,:])
def pos(i):
    return (i-start)%64
def block(i):
    return (i-start)//64
def val(i,h):
    assert start<=i<stop and block(i)==block(h)
    return K[pos(i),pos(h)]
def pm(t):
    return 1-2*(t&1)
def Psign(a):
    return pm(f.code[a].bit_count()//4)
def bit(a,i):
    return pm(f.code[a]>>i)

# By the signed-edge lemma, for E with E U^(-j) singleton, replacing
# the column E by E+A, A=d intersect translation(t^(U^j)), multiplies
# the entry at row F by (-1)^|F intersect A|. K obeys the same rule.
# Thus agreement with K propagates along edges for a fixed row.
# Affine inversion gives the same conclusion for a fixed column.
parent=list(range(stop))
def root(i):
    while parent[i]!=i:
        i=parent[i]
    return i
def join(i,h):
    parent[root(i)]=root(h)

def components():
    g=f.omega
    for j in range(1,13):
        g=f.singer(g)
        for i in np.flatnonzero(U[13-j][start:stop]>=stop)+start:
            _,_,d,E=f.short[i]
            A=f.code[g&f.m]&f.code[d]
            F=E^A
            h=f.index[f.pauli(d^(f.omega if F.bit_count()&2 else 0),F)]
            assert block(i)==block(h)
            join(int(i),h)
    return {root(i) for i in range(start,stop)}

groups=components()
gset={}
for i in range(start,stop):
    gset.setdefault(root(i),[]).append(i)
assert len(groups)==1296
assert all(len(G)==1 or all(any(U[j][i]>=stop for j in range(1,13)) for i in G) for G in gset.values())
print('Component sizes',Counter(map(len,gset.values())))
vis={}
for r,G in gset.items():
    vis[r]={j:next(i for i in G if U[j][i]>=stop) for j in range(1,13)
        if any(U[j][i]>=stop for i in G)}
assert sum(not t for t in vis.values())==150
known={}
samples=[]
pending=[]
for d in range(759):
    t=start+64*d
    V=sorted({root(i) for i in range(t,t+64) if vis[root(i)]})
    for r,s in combinations_with_replacement(V,2):
        common=sorted(set(vis[r])&set(vis[s]))
        if common:
            j=common[0]
            samples.append((j,vis[r][j],vis[s][j]))
            known[r,s]=known[s,r]=1
        else:
            pending.append((r,s))
assert (len(samples),len(pending))==(1824,24)
print('Visible unordered component pairs, direct and pending',len(samples),len(pending))
def via(r,s):
    for j,i in vis[r].items():
        for h in gset[s]:
            q=U[j][h]
            if not start<=q<stop:
                continue
            d0=start+64*block(q)
            rows=[z for z in range(d0,d0+64) if U[13-j][z]>=stop]
            if all((root(z),root(q)) in known for z in rows):
                return j,i,h
for r,s in pending:
    t=via(r,s) or via(s,r)
    assert t
    samples.append(t)
print('Sample distribution',Counter(j for j,i,h in samples))
def check():
    # transpose() multiplies by S on the left, so applying it to
    # selected unit columns gives those columns of S. Each integer
    # before reduction has absolute value at most 64 times 2.
    _,transpose=f.spin(both=True)
    Rlow=f.lattice()%3
    R=np.eye(24,dtype=int)
    idx=np.arange(2048)
    parity=np.array([Psign(a) for a in range(2048)])
    bits=np.array([[bit(a,i) for i in range(24)] for a in range(2048)])
    for j in range(1,max(j for j,i,h in samples)+1):
        R=R@Rlow%3
        p=P[-j]
        t,b=p&f.m,p>>12&f.m
        assert not p>>24 and t<2048
        targets=set()
        for jj,i,h in samples:
            if j!=jj: continue
            targets.add((U[j][i]-stop)//24)
            if U[j][h]>=stop:
                targets.add(((U[j][h]-stop)//24)^t)
        if not targets: continue
        T=np.array(sorted(targets))
        C={a:k for k,a in enumerate(T)}
        A=np.zeros((4096,2*len(T)),dtype=np.float32)
        A[np.r_[T,T^f.omega],np.arange(2*len(T))]=1
        for _ in range(j):
            A=f.trits(transpose(A))
        # Use 1/2 = -1 in F3 for the M,N basis change.
        left,right=np.hsplit(A.astype(np.int16),2)
        even=-(left+right)%3
        odd=-(left-right)%3
        MM=(even[idx]+even[idx^f.omega])%3
        NM=(even[idx]-even[idx^f.omega])%3
        MN=(odd[idx]+odd[idx^f.omega])%3
        if (b&f.omega).bit_count()%2: MN=MM
        for jj,i,h in samples:
            if j!=jj: continue
            w=U[j][i];q=U[j][h]
            u,l=divmod(int(w)-stop,24)
            lhs=Psign(u)*signs(p)[w]*sg[j][i]*val(i,h)*sg[j][h]
            if q>=stop:
                v,r=divmod(int(q)-stop,24)
                rhs=bit(v,r)*np.sum(NM[:,C[u]]*parity*MN[:,C[v^t]]*pm((v&b).bit_count())*(bits@(R[:,l]*R[:,r])))
            else:
                rhs=0
                d0=start+64*block(q)
                for z in range(d0,d0+64):
                    wp=U[13-j][z]
                    if wp<stop: continue
                    a,k=divmod(int(wp)-stop,24)
                    rhs+=MM[a,C[u]]*R[k,l]*Psign(a)*sg[j][wp]*signs(p)[z]*val(z,q)
            assert (lhs-rhs)%3==0,(j,i,h,q,lhs,rhs)
    print('All line-comparison samples passed.')
check()
