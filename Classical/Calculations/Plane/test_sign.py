# SPDX-License-Identifier: Apache-2.0
"""Check local signs and incidence for the star(0) convention of fromflag.py.

NumPy only. Use python3 -B test_sign.py. The local block tests are exhaustive.
The final test on the implemented operators is a deterministic vector check.
"""
from functools import lru_cache, reduce
import numpy as np
import fromflag as f

N = 2048 * 24
I = np.arange(3*N)
J = np.arange(N)
ONE = np.ones(N, dtype=np.int16)
REPS = np.asarray(f.representatives)
X = -1                    # distinguished symbol, never a Pauli label
P = [f.point(i) for i in range(13)]
S = [f.star(i) for i in range(13)]
def product(xs):
    return reduce(f.mul, xs, 0)
v = product(P)
def comm(x,y):
    return f.mul(x,y)^f.mul(y,x)
def signed(bits):
    return (1-2*(bits&1)).astype(np.int16)
bits = np.array([k.bit_count() for k in range(4096)],dtype=np.int16)
labels = np.asarray([a[0] for a in f.short])
@lru_cache(None)
def signs(q):
    """All conjugation signs, independently from the sign of a Pauli lift."""
    return signed(bits[(labels>>12)&q&f.m]+bits[labels&(q>>12)&f.m])

@lru_cache(None)
def monomial(q):
    """Image indices and signs on singles and both spin copies, in row convention."""
    if q==X:
        d = np.asarray([f.code[i] for i in REPS])
        a = signed(d[:,None]>>np.arange(24)).ravel()
        b = signed(np.array([int(c).bit_count()//4 for c in d])).repeat(24)
        return (I+N)%(3*N),np.concatenate([b,a*b,a])
    a,b,s=q&f.m,(q>>12)&f.m,q>>24
    d = REPS^a
    rev = d > (d^f.omega)
    tgt = np.minimum(d,d^f.omega)
    assert np.array_equal(REPS,np.arange(2048))
    k = ((24*tgt[:,None])+np.arange(24)).ravel()
    phase = signed(bits[d&b]+s).repeat(24)
    correction = signed(rev.astype(int)).repeat(24)
    M = (k+N,phase)
    A = (k+2*N,phase*correction)
    if (b&f.omega).bit_count()&1: M,A=A,M
    return (np.concatenate([J,M[0],A[0]]),
            np.concatenate([signs(q)[-N:],M[1],A[1]]))

def mono_word(word):
    k,h=I,np.ones_like(I,dtype=np.int16)
    for q in word:
        j,t=monomial(q)
        h=h*t[k]
        k=j[k]
    return k,h

def kernel_pair():
    # e_ij -> B+C -> B-C -> e_ij in the chosen signed basis.
    cycle=np.array([[1,0,0],[0,1,1],[0,1,-1]],dtype=np.int16)
    return cycle.T @ np.diag(np.array([1,2,2],dtype=np.int16)) @ np.roll(cycle,-1,axis=0)%3

def kernel_octad():
    # Even subsets of an octad, represented by the unique member missing bit 7.
    even=np.array([i for i in range(128) if i.bit_count()%2==0])
    # Reorder to the six low bits, matching the data layout.
    even=even[np.argsort(even%64)]
    return -signed(bits[even[:,None]&even]+bits[even[:,None]]//2)

def block_signs(q,n):
    b=signs(q)
    if n==3: return np.stack([np.ones(276,dtype=np.int16),b[:276],b[276:552]],axis=1)
    return b[552:-N].reshape(759,64)

def diagonal_word(word,goal,M):
    n=len(M)
    # Group blocks by all diagonal signs used in this test, including the goal.
    patterns={q:block_signs(q,n) for q in set(word+[goal]) if q!=X}
    rows=np.hstack(list(patterns.values()))
    _,ix=np.unique(np.packbits(rows<0,axis=1),axis=0,return_index=True)
    start=np.eye(n,dtype=np.int16)[None,:,:]
    A=start
    for q in word:
        if q==X: A=A@M%3
        else: A=A*patterns[q][ix,None,:]
    assert np.array_equal(A%3,(start*patterns[goal][ix,None,:])%3)

def verify(word,goal=0):
    a,b=mono_word(word)
    c,d=monomial(goal)
    assert np.array_equal(a,c) and np.array_equal(b,d)
    diagonal_word(word,goal,kernel_pair())
    diagonal_word(word,goal,kernel_octad())
    # The remaining 24 diagonal entries are fixed by every letter.

def pauli(q,y):
    """Direct action in the raw 4096 coordinates, independent of monomial()."""
    A,L,minus,plus=y
    a,b,s=q&f.m,(q>>12)&f.m,q>>24
    raw=np.empty((4096,24),dtype=np.float32)
    raw[REPS],raw[REPS^f.omega]=plus+minus,minus-plus
    t=np.arange(4096)
    out=raw[t^a]*signed(s+bits[t&b])[:,None]
    m,p=out[REPS],out[REPS^f.omega]
    return A,L*signs(q)%3,(-m-p)%3,(p-m)%3

def apply(y,word,U,T):
    for g in word:
        if g=='U': y=U(y)
        elif g==X: y=T(y)
        else: y=pauli(g,y)
    return y

def action_check():
    U=f.act_u(f.lattice().astype(np.float32),f.spin())
    T=f.act_x()
    rng=np.random.default_rng(1933)
    y=tuple(rng.integers(0,3,size=x.shape).astype(np.float32) for x in f.startstate())
    y[0][:]=(y[0]+y[0].T)%3
    def test(w): return apply(y,w,U,T)
    assert f.equal(test(['U']*13),y) and f.equal(test([X]*3),y)
    for k in range(24):
        assert f.equal(test([1<<k,'U']),test(['U',f.singer(1<<k)]))
    for t,flip in [([X],0),([v,X,X,v],f.Z)]:
        # P_i L_0 = p_i X. Simultaneous translation covers all ordered flags.
        for i in range(13):
            word=[P[i]]+t
            assert f.equal(test(word*(3 if i in f.D else 2)),y)
            assert not f.equal(test(word),y)
        # L_0 L_j = X^-1 p_{-j} X^(U^j).
        for j in range(1,13):
            word=2*t+[P[-j]]+['U']*(13-j)+t+['U']*j
            assert f.equal(test(word*2),y)
            assert not f.equal(test(word),y)
        for i in f.D:
            a,b,c=sorted(f.D-{i})
            word=([P[a]]+t+[P[b],P[c]])*3
            assert f.equal(test(word),test([S[i]^flip]))
    print('Implemented matrices on one deterministic probe: both projections passed.')

def main():
    if not __debug__: raise RuntimeError('Run without -O.')
    assert product(S)==0 and product(S[i] for i in f.D)==(f.Z^f.omega)
    for i in range(13):
        assert f.singer(P[i])==f.mul(P[i-1],P[12])
        assert f.singer(S[i])==S[i-1]
        assert f.mul(P[i],P[i])==f.mul(S[i],S[i])==0
        for j in range(13):
            assert comm(P[i],P[j])==comm(S[i],S[j])==0
            assert comm(S[i],P[j])==f.Z*((i==j)^(i==0))
    print('Signed Pauli products and Singer transport passed.')
    verify([X]*3)
    for name,t,flips in [('selected',[X],set()),('opposite',[v,X,X,v],f.D),
                         ('inverse only',[X,X],{0})]:
        for i in range(13):
            verify(([P[i]]+t)*(3 if i in f.D else 2))
        for i in sorted(f.D):
            a,b,c=sorted(f.D-{i})
            word=([P[a]]+t+[P[b],P[c]])*3
            verify(word,S[i]^(f.Z if i in flips else 0))
        print(name,'all local blocks passed, star signs reversed at',sorted(flips))
    assert product(s^f.Z for s in S)==f.Z
    # The plain inverse gives contradictory values for the same star after transport.
    assert f.singer(S[1])!=(S[0]^f.Z)
    action_check()
if __name__=='__main__':main()
