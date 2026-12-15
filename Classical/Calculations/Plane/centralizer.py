# SPDX-License-Identifier: Apache-2.0
"""Local arithmetic for Centralizer.md. Optional --stored /path/to/transports.json.

The optional check measures the supplied representatives. Orbit coverage is
a separate computation and is never inferred from the representatives alone.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

p = 127
def residue(x):
    return x.numerator * pow(x.denominator,-1,p) % p

def local():
    n,m = 196560,11935123200
    values = [F(n+m,6), (n*F(23,6)+m*F(1,3))/299, (4*n+m*F(15,2))/98280, F(0)]
    assert values==[1989219960,13308120,910808,0]
    assert list(map(residue,values))==[37,44,91,0]
    print("Moment residues",list(map(residue,values)))
    assert 8292375*24*4096*2==1630347264000
    # Mixed Singer row, both over Q and after reduction.
    R = f.lattice()
    assert np.count_nonzero(R[0]%p)>1
    labels = np.array([row[0] for row in f.short])
    lines = np.stack([f.decode(int(s)) for s in labels])
    # Compare B_{01} with every short line. G-transitivity supplies the rest.
    diff = lines[:,0]-lines[:,1]
    assert np.all(diff%2==0)
    h = diff//2
    assert set(np.unique(abs(h)))=={0,1,2,4}
    b = f.dual(3)
    polar = np.array([(int(s)&b).bit_count()%2 for s in labels])
    assert np.array_equal(h%2,polar)
    assert np.array_equal((h*h)%p==1,polar.astype(bool))
    w0 = f.pauli(0,1)
    v = f.decode(w0)
    assert np.array_equal(v, np.array([-3]+[1]*23))
    assert np.all((v*v)%p==np.array([9]+[1]*23))
    assert np.all((np.outer(v,v)%p)!=0)
    assert F(int((v**4).sum()),256)==F(13,32)
    assert residue(F(13,32))==52 and residue(F(1,2))==64
    print("Polar test on 98280 labels, mixed Singer row and 4A arithmetic passed.")

def stored(path):
    from importlib.metadata import version
    from mmgroup import MM0,MMV,XLeech2
    assert version('mmgroup')=='1.0.8'
    reps = json.loads(Path(path).read_text())['reps']
    P = MMV(p)('Axis',XLeech2('short',5))
    traces = {}
    fixed = set()
    for name,w in reps.items():
        a = P * MM0(w)
        A = a['A'].astype(np.int64)
        raw = a.as_bytes().astype(np.int64)
        L = raw[300:98580]
        B = raw[98580:]
        tr = int((A@A).trace()%p)
        assert np.array_equal(A,A.T) and int(A.trace())%p==2
        assert (tr+L@L+B@B)%p==8
        assert tr not in traces
        traces[tr]=name
        if not B.any():
            fixed.add(name)
        if name=='4A':
            assert np.array_equal(A,np.diag([72]+[8]*23))
            assert np.array_equal(np.flatnonzero(L),np.arange(552))
            assert np.array_equal(np.flatnonzero(B),[49152])
            assert B[49152]==125 and int(a['Y',0,0])==125
    assert len(traces)==12 and fixed=={'2A','2B'}
    assert (traces[4],traces[64],traces[52])==('2A','2B','4A')
    print("Stored representatives",dict(sorted(traces.items())))
    print("Zero spin exactly at 2A and 2B. 4A has middle support 0–551 and spin −2 Y[0,0].")

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--stored',type=Path)
    args=parser.parse_args()
    local()
    if args.stored is not None:
        stored(args.stored)
