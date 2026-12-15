# SPDX-License-Identifier: Apache-2.0
"""The finite ingredients of Forced.md. Requires NumPy only."""
import numpy as np
import fromflag as f

def verify():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    controls=[f.star(i) for i in sorted(f.infty)]
    controls += [f.mul(f.point(2),f.point(i)) for i in sorted(f.affine-{2})]
    assert all(not q & (f.m | f.Z) for q in controls)
    def joint(d):
        return tuple(((q>>12)&d).bit_count()%2 for q in controls)
    assert joint(f.omega)==joint(0)
    assert len(set(map(joint,[0]+f.octads)))==760
    assert len({f.dual((1<<i)|(1<<j)) for i,j in f.pairs}|{0})==277
    for d in f.octads:
        masks=f.span([b&f.code[d] for b in f.B])
        assert len(set(masks))==128 and all(not a.bit_count()%2 for a in masks)
    print("759 distinct octad characters, 276 distinct pair characters and all restrictions passed.")

    # A representative eight-set. Scaling by 1/8 in F3 means negating.
    masks=[a for a in range(128) if a.bit_count()%2==0]
    H=np.array([[-(-1)**((a&b).bit_count()) for b in masks] for a in masks])
    j=np.array([(-1)**(a.bit_count()//2) for a in masks])
    I=np.eye(64,dtype=int)
    X=(j[:,None]*H)%3
    assert not np.any((H@H-I)%3) and not np.any((X@X@X-I)%3)
    # Each listed index is its own inverse. Their xor is the addition law.
    r=np.ones(64,dtype=int)
    r[0]=-1
    twisted=X*r[None,:]*r[:,None]
    JX=j[:,None]*twisted
    assert not np.any((JX@JX-I)%3) and not np.any((twisted@twisted@twisted-I)%3)
    for k,a in enumerate(masks):
        image=[masks.index(a^b) for b in masks]
        sign=-H[k]*j[k]
        assert np.array_equal((sign[:,None]*X)%3,(j[k]*X[:,image])%3)
        got=(twisted.T@(sign[:,None]*twisted))%3
        expected=(j[k]*I[image])%3
        assert np.array_equal(got!=0,expected!=0)
        assert np.array_equal(got,expected)==(k==0)
    print("All 64 signed translations passed. A one-coordinate sign changes 63 of 64 lifts.")

    p=I[:3,:3][[0,2,1]]
    t=np.diag([1,-1,-1])
    u=np.diag([-1,1,-1])
    for alpha in (1,-1):
        x=np.array([[0,alpha,0],[0,0,1],[alpha,0,0]])
        assert np.array_equal(p@x@p,x.T) and np.array_equal(t@x,x@u)
        assert np.array_equal(x@x@x,I[:3,:3])
        assert bool(np.all(x.sum(axis=0)==1))==(alpha==1)
    print("Both orientations pass inversion and the cube. The fixed line selects +.")

if __name__=="__main__":
    verify()
