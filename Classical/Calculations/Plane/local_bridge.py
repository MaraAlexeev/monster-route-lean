# SPDX-License-Identifier: Apache-2.0
"""Transport the local generators, frame and short axes. See Comparison.md.
Only for the comparison. Requires the monomial x,d,y formulas of Seysen.
"""
import numpy as np
from mmgroup import MM0
from mmgroup.mm_op import mm_aux_index_sparse_to_leech as leech
import bridge as b
from test_sign import pauli
f=b.f

def check():
    # Give each coordinate a different nonempty binary column.
    numbers=np.arange(1,196885)
    x=f.act_x()
    for digit in range(18):
        v=f.startstate()
        values=(numbers>>digit)&1
        for t,part in zip(v[1:],np.split(values[300:],[98280,98280+49152])):
            t[:]=part.reshape(t.shape)
        a=v[0]
        a[np.tril_indices(24,-1)]=values[24:300]
        a[:]=np.tril(a,-1)+np.tril(a,-1).T+np.diag(values[:24])
        w=b.V('V',b.encode(v))
        ix=x(x(v))
        for i in range(24):
            q=b.cv(1<<i).value
            got=(w*MM0('q',q)).as_bytes()
            assert np.array_equal(got,b.encode(pauli(1<<i,v)))
            if i<12:
                got=(w*MM0('y',(q>>12)&4095)).as_bytes()
                assert np.array_equal(got,b.encode(x(pauli(1<<i,ix))))
    print("Signed coordinate tests passed for 24 Pauli and 12 coordinate generators.")
    frame=0
    for i in range(12):
        if f.omega>>i&1:
            frame ^= b.cv(1<<i).value & 0xffffff
    assert frame == (b.cv(f.omega).value & 0xffffff) == 0x800000
    row=np.empty(24,dtype=np.int32)
    for i,(label,*_) in enumerate(f.short):
        leech(b.sparse(int(b.idx[i])),row)
        r=row[b.per]
        s=f.decode(label)
        assert np.array_equal(r,s) or np.array_equal(-r,s),i
    print("Standard frame and all 98280 short lines agree.")
    assert b.V('V',b.encode(f.startstate()))==b.V('A',1,0)
    P=b.V('Axis',b.XLeech2('short',5)).as_bytes()
    assert np.array_equal(P,b.V('I',3,2).as_bytes())
    assert np.count_nonzero(P[300:])==1 and P[305] in (1,2)
    leech(b.sparse(305),row)
    assert np.array_equal((np.outer(row,row)%3),b.V('V',P)['A'])
    print("Starting vector and short axis agree.")

if __name__=='__main__':
    check()
