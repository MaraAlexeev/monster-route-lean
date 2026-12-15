# SPDX-License-Identifier: Apache-2.0
"""Separate comparison only. The construction itself is in fromflag.py.
Check both conjugacy equations on all 196884 basis vectors with --all.
"""
import sys
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'Finite'))
import fromflag as f
from mmgroup import mat24 as M, XLeech2
from mmgroup.bimm.p3_to_mm import DICT_POINT_MOG as pm, DICT_LINE_MOG as lm, DICT_POINT_MOG_COLUMN as im, compute_P0, compute_StarP3
from crayon import U, X, version
assert version("mmgroup")=="1.0.8"
from itertools import combinations
per=[(pm|im)[i] for i in f.both]+[lm[i] for i in f.both]
def chart(m):
    return sum((1<<p) for i,p in enumerate(per) if m>>i&1)
b=[M.vect_to_gcode(chart(x)) for x in f.B]
gcode=f.span(b)
def parity(i):
    return sum(M.ploop_cocycle(b[u],b[v]) for u,v in combinations(range(12),2) if i>>u&1 and i>>v&1)%2
bits=f.m
to=[0]*4096
for i in range(4096):
    to[sum(((x&i).bit_count()&1)<<j for j,x in enumerate(b))]=i
assert len(set(to))==4096
phase=[parity(x) for x in range(4096)]
def cv(x):
    d=x&bits
    y=(x&f.Z)^(phase[d]<<24)^(gcode[d]<<12)^to[((x>>12)^f.theta[d])&bits]^M.ploop_theta(gcode[d])
    return XLeech2(y)
for i in range(13):
    p,s=f.point(i),f.star(i)
    assert cv(p)==compute_P0(i) and cv(s)==compute_StarP3(i)
for i in range(24):
    for j in range(24):
        assert cv(f.mul(1<<i,1<<j))==cv(1<<i)*cv(1<<j)
    assert cv(f.singer(1<<i))==cv(1<<i)*U
import numpy as np
from mmgroup import MMV
from mmgroup.mm_op import mm_aux_index_extern_to_sparse as sparse, mm_aux_index_sparse_to_leech2 as label
V=MMV(3)
labels={label(sparse(i)):i for i in range(300,98580)}
assert len(labels)==98280
def mapping():
    L= [cv(x[0]).value for x in f.short]
    perm = [labels[y%f.Z] for y in L]
    sign = [1-2*(y//f.Z) for y in L]
    mi,pl=[],[]
    for j,(d,i) in enumerate((d,i) for d in f.representatives for i in range(24)):
        k=perm[j+49128]-49428
        a,p=divmod(k,24)
        assert a==gcode[d]%2048 and p==per[i]
        u=int(M.gcode_to_vect(a))
        w=u.bit_count()//4
        mi.append(sign[j+49128]*(1-2*((w+(u>>p))&1)))
        pl.append(sign[j+49128]*(1-2*((w+(f.code[d]>>i))&1)))
    indices=np.array(perm+[k+98304 for k in perm[49128:]]+[k+49152 for k in perm[49128:]])
    signs=np.array(sign+mi+pl)
    assert np.array_equal(np.sort(indices),np.arange(300,196884))
    return indices,signs
idx,sig=mapping()
def encode(v):
    out=np.zeros(196884,dtype=np.int32)
    A=np.zeros((24,24))
    A[np.ix_(per,per)]=v[0]
    out[:24]=np.diag(A)
    out[24:300]=A[np.tril_indices(24,-1)]
    out[idx]=sig*np.concatenate([x.ravel() for x in v[1:]])
    return (out%3).astype(np.uint8)

def tests(n):
    R=f.lattice().astype(np.float32)
    S=f.spin()
    ops=[(X,f.act_x()), (U,f.act_u(R,S))]
    rng=np.random.default_rng(10378)
    for i in range(n):
        v=tuple(rng.integers(0,3,size=x.shape).astype(np.float32) for x in f.startstate())
        v[0][:]=(v[0]+v[0].T)%3
        code=V('V',encode(v))
        assert np.array_equal(code.as_bytes(),encode(v))
        for name,op in ops:
            y=encode(op(v)); w=(code*name).as_bytes()
            assert np.array_equal(y,w)
    print('Signed basis change passed',n,'dense pairs',flush=True)

def exhaustive():
    R=f.lattice().astype(np.float32)
    S=f.spin()
    x=f.act_x()
    u=f.act_u(R,S)
    count=0
    # Symmetric part, plus the two 276-dimensional pair families.
    for k in range(852):
        if k<24:
            v=f.startstate(k,k)
        elif k<300:
            v=f.startstate(*f.pairs[k-24])
        else:
            v=f.startstate()
            v[0][:]=0
            v[1][k-300]=1
        w=V('V',encode(v))
        for g,h in [(X,x),(U,u)]:
            assert np.array_equal((w*g).as_bytes(),encode(h(v)))
        count+=1
    print(count,'basis vectors checked on both moves',flush=True)
    target=np.zeros(196884,dtype=np.uint8)
    def check(i,op,j,val):
        # val at output j, signs and indices expressed in the flag basis
        a=idx[j]
        target[a]=(sig[i]*sig[j]*val)%3
        assert np.array_equal(target,(V('E',int(idx[i]))*op).as_bytes()),(i,op)
        target[a]=0

    # U is a signed permutation of the 98280 labels.
    # X has one common octad matrix and a signed three-cycle elsewhere.
    z=f.startstate()
    z[0][:]=0
    octad=[]
    for k in range(64):
        z[1][552+k]=1
        octad.append(x(z)[1][552:616].astype(np.int32))
        z[1][552+k]=0
    z[1][-49152:]=1
    z[2][:]=z[3][:]=1
    yy=x(z)
    w0=98280-49152
    for i in range(552,98280):
        check(i,U,f.perm[i],int(f.sign[i]))
        if i<w0:
            k=(i-552)%64
            check(i,X,np.arange(i-k,i-k+64),octad[k])
        else:
            check(i,X,i+49152,int(yy[2].ravel()[i-w0]))
        count+=1
        if count%25000==0: print(count,'checked',flush=True)
    # The remaining 98304 inputs are pure tensors. Apply the spin
    # matrix to one basis vector, then the 24-dimensional matrix to
    # each coordinate. Read out the same two halves as in act_u.
    a=np.array(f.representatives)
    b=a^f.omega
    for side in [0,1]:
        for k in range(2048):
            e=np.zeros((4096,1),dtype=np.float32)
            e[a[k]]=1
            e[b[k]]=1 if side==0 else -1
            d=S(e)
            out=np.concatenate([-d[b]-d[a],d[b]-d[a]]).ravel().astype(np.int32)
            nz=np.flatnonzero(out%3)
            j=(98280+nz[:,None]*24+np.arange(24)).ravel()
            for t in range(24):
                col=24*k+t
                i=98280+49152*side+col
                check(i,U,j,(out[nz,None]*R[t].astype(np.int32)).ravel())
                if side==0:
                    check(i,X,i+49152,int(yy[3].ravel()[col]))
                else:
                    check(i,X,i-98304,int(yy[1][w0+col]))
                count+=1
                if count%25000==0: print(count,'checked',flush=True)
    assert count==196884
    print('Exhaustive comparison passed on both generators:',count,'vectors each.')

if __name__=='__main__':
    tests(4)
    if '--all' in sys.argv:exhaustive()
