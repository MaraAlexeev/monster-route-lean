# SPDX-License-Identifier: Apache-2.0
"""Check the mod-3 orbit inputs to Centralizer3.md using the supplied finite certificates.

Run with the path to the Finite directory. This check uses mmgroup's
local actions and the unordered triality-coset property as inputs.
"""
from pathlib import Path
import argparse
import json
import sys
from importlib.metadata import version
import numpy as np
from mmgroup import MM0,MMV,XLeech2

def rank3(mat):
    a = mat.astype(np.int64) % 3
    i = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[i:,j])
        if not len(nz):
            continue
        k = i+nz[0]
        a[[i,k]] = a[[k,i]]
        a[i] = a[i]*a[i,j]%3
        a[i+1:] = (a[i+1:]-a[i+1:,j,None]*a[i])%3
        i += 1
    return i

def check(directory):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert version('mmgroup')=='1.0.8'
    sys.path.insert(0,str(directory.resolve()))
    from first import first_sizes
    data=json.loads((directory/'transports.json').read_text())
    def word(w,local=False):
        assert w.startswith('M<') and w.endswith('>')
        if w!='M<1>':
            for atom in w[2:-1].split('*'):
                assert atom[0] in ('dxypl' if local else 'dxyplt') and atom[1]=='_'
        return MM0(w)
    P=MMV(3)('Axis',XLeech2('short',5))
    reps={k:P*word(w) for k,w in data['reps'].items()}
    support={}
    rank={}
    fixed=set()
    for k,v in reps.items():
        a=v.as_bytes()
        rank[k]=rank3(v['A'])
        support[k]=int(np.count_nonzero(a[300:98580]))
        if not np.any(a[98580:]):
            fixed.add(k)
    assert len(set(support.values()))==len(reps)==12
    assert fixed=={'2A','2B'} and support['2B']==120 and rank['2B']==8
    assert [k for k in reps if rank[k]==23]==['4A'] and support['4A']==506
    print('Middle support sizes',support)
    print('Symmetric ranks',rank)
    sizes=first_sizes(P,reps,word)
    assert sizes['2A']==196560 and sizes['2B']==11935123200
    assert sizes['4A']==8292375*24*4096*2
    assert sum(sizes.values())==97239461142009186000
    print('2B',sizes['2B'],'4A',sizes['4A'],'orbit',sum(sizes.values()))
    assert (1989219960-13308120)==24*82329660
    assert [v%3 for v in (13308120,82329660,910808)]==[0,0,2]

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    check(parser.parse_args().directory)
