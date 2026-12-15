# SPDX-License-Identifier: Apache-2.0
"""All columns of the line involutions. Python 3.10+ and NumPy, no group package."""
import numpy as np
import fromflag as f
from point_word import split, P
from test_sign import pauli

def power(x,k):
    for _ in range(k):
        x=f.singer(x)
    return x

def in_order(v,p):
    dest=np.empty_like(v)
    dest[p]=v
    return dest

def multiplier():
    # Relabel both points and lines by i -> 3i.
    perm=np.array([3*i%13-1 for i in range(1,13)])
    coords=np.r_[perm,perm+12]
    def change(a,p=perm):
        return sum(1<<int(j) for i,j in enumerate(p) if a>>i&1)
    bits=[change(a) for a in range(4096)]
    def q(x):
        return (x&f.Z)|bits[x&f.m]|(bits[(x>>12)&f.m]<<12)
    assert all(change(f.code[i],coords)==f.code[v] for i,v in enumerate(bits))
    for i in range(13):
        assert q(P[i])==P[3*i%13] and q(f.star(i))==f.star(3*i%13)
    for x in f.hi+f.lo:
        assert q(f.singer(x))==power(q(x),3)
    for a in f.short:
        g=q(a[0])
        assert g in f.index
        v=in_order(f.decode(a[0]),coords)
        t=f.decode(g)
        assert np.array_equal(v,t) or np.array_equal(v,-t)
    print('Multiplier preserves signed labels, lines, code and point operations.',flush=True)

def solve(k):
    # Point pairs supported off both L_0 and L_{-k} commute with both flags.
    pts=sorted(set(range(13))-f.D-{(i+k)%13 for i in f.D})
    assert len(pts)==6
    qs=[f.mul(P[pts[0]],P[i]) for i in pts[1:]]
    values,raw=split(qs)
    dest,after=split([power(q,k) for q in qs])
    assert np.array_equal(raw,raw[np.arange(4096)^(P[k]&f.m)])
    label=np.arange(98280)
    for _ in range(k):
        label=f.perm[label]
    assert np.array_equal(values[300:98580],dest[300:98580][label])
    blocks=[np.flatnonzero(values==i) for i in range(32)]
    assert sum(map(len,blocks))==196884
    R=f.lattice().astype(np.float32)
    S,ST=f.spin(both=True)
    U=f.act_u(R,S)
    X=f.act_x()
    ix=np.arange(2048)
    iy=ix^f.omega
    def inverse(y):
        A,L,M,N=y
        E=np.empty((4096,24),dtype=np.float32)
        E[ix],E[iy]=M+N,M-N
        F=ST(E)@R.T
        return (f.trits(R@A@R.T),f.trits(L[f.perm]*f.sign),
                f.trits(-F[ix]-F[iy]),f.trits(F[iy]-F[ix]))
    def line(v):
        v=pauli(P[k],X(X(v)))
        for _ in range(k):
            v=U(v)
        v=X(v)
        for _ in range(k):
            v=inverse(v)
        return v
    a,b=np.triu_indices(24)
    n=max(map(len,blocks))
    print('Step',k,'probes',n,flush=True)
    for i in range(n):
        w=np.zeros(196884,dtype=np.float32)
        w[[g[i] for g in blocks if i<len(g)]]=1
        A=np.zeros((24,24),dtype=np.float32)
        A[a,b]=A[b,a]=w[:300]
        v=A,w[300:98580],w[98580:147732].reshape(2048,24),w[147732:].reshape(2048,24)
        assert f.equal(line(line(v)),v),i
        if i%2000==1999:
            print('Checked',i+1,flush=True)
    print('Step',k,'passed on all 196884 coordinates.',flush=True)

if __name__=='__main__':
    multiplier()
    for k in [1,2]:
        solve(k)
