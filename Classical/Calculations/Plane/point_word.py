# SPDX-License-Identifier: Apache-2.0
"""All-coordinate check of the point-pair word. Python 3.10+, NumPy."""
from test_sign import f,np,signs,bits,P
if not __debug__: raise RuntimeError('Run without -O.')

def split(qs):
    # Encode the simultaneous signs of five commuting diagonal elements.
    L=np.zeros(98280,dtype=np.int32)
    raw=np.zeros(4096,dtype=np.int32)
    for i,q in enumerate(qs):
        assert q & (f.m|f.Z)==0
        L|=(signs(q)<0).astype(np.int32)<<i
        raw|=(bits[np.arange(4096)&(q>>12)].astype(np.int32)&1)<<i
    # X preserves each packet, and the two spin basis changes do too.
    assert np.all(L[:552]==0)
    A=L[552:-49152].reshape(759,64)
    assert np.all(A==A[:,0,None])
    assert np.array_equal(raw,raw[np.arange(4096)^f.omega])
    spin=raw[f.representatives].repeat(24)
    assert np.array_equal(spin,L[-49152:])
    return np.concatenate([np.zeros(300,dtype=np.int32),L,spin,spin]),raw

def packets():
    points=sorted(set(range(13))-f.D-{(i+1)%13 for i in f.D})
    assert points==[5,6,7,8,11,12]
    qs=[f.mul(P[points[0]],P[i]) for i in points[1:]]
    qs1=[f.singer(q) for q in qs]
    assert qs1==[f.mul(P[points[0]-1],P[i-1]) for i in points[1:]]
    values,raw=split(qs)
    values1,raw1=split(qs1)
    # Verify U sends each packet to the corresponding packet after the shift.
    assert np.array_equal(values[300:98580],values1[300:98580][f.perm])
    diag=[x for x in f.hi if not x&f.m]
    t=next(t for t in range(4096) if all(f.phase(x,t)==1 for x in diag))
    support=np.unique([(x&f.m)^t for x in f.hi])
    rows=np.array([x&f.m for x in f.lo])
    assert np.all(raw[:,None]==raw1[support[None,:]^rows[:,None]])
    assert np.array_equal(raw,raw[np.arange(4096)^P[1]])
    blocks=[np.flatnonzero(values==k) for k in range(32)]
    assert all(len(b)>0 for b in blocks)
    assert np.array_equal(np.sort(np.concatenate(blocks)),np.arange(196884))
    print('Character dimensions:',[len(b) for b in blocks],flush=True)
    return blocks

def moves():
    R=f.lattice().astype(np.float32)
    S,ST=f.spin(both=True)
    U=f.act_u(R,S)
    ix=np.asarray(f.representatives)
    iy=ix^f.omega
    def inverse(y):
        A,L,M,N=y
        E=np.empty((4096,24),dtype=np.float32)
        E[ix],E[iy]=M+N,M-N
        F=ST(E)@R.T
        return (f.trits(R@A@R.T),f.trits(L[f.perm]*f.sign),
                f.trits(-F[ix]-F[iy]),f.trits(F[iy]-F[ix]))
    def Y(y):
        return inverse(X(U(y)))
    X=f.act_x()
    assert P[1]==1 and np.array_equal(ix,np.arange(2048))
    j=ix^1
    s=signs(P[1])
    def point(y):
        A,L,M,N=y
        return A,f.trits(L*s),M[j],N[j]
    return X,Y,point

def run():
    blocks=packets()
    X,Y,point=moves()
    a,b=np.triu_indices(24)
    count=0
    size=max(map(len,blocks))
    for i in range(size):
        raw=np.zeros(196884,dtype=np.float32)
        locs=[block[i] for block in blocks if i<len(block)]
        raw[locs]=1
        A=np.zeros((24,24),dtype=np.float32)
        A[a,b]=A[b,a]=raw[:300]
        v=A,raw[300:98580],raw[98580:147732].reshape(2048,24),raw[147732:].reshape(2048,24)
        # x y x^-1 = p_1 x^-1 y is equivalent to x y x^-1 y^-1 x = p_1.
        assert f.equal(X(X(Y(X(v)))),Y(X(X(point(v))))),i
        count+=len(locs)
        if (i+1)%2000==0: print(i+1,'probes,',count,'basis vectors',flush=True)
    assert count==196884
    print('A4 point word verified with',size,'probes on all',count,'basis vectors.')
if __name__=='__main__':run()
