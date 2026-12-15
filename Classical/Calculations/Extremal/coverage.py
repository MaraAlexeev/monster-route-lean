# SPDX-License-Identifier: Apache-2.0
"""Project-local graph check through 16 vertices, without a graph catalogue."""
import sys
from pathlib import Path
from itertools import combinations
from collections import Counter

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'AxisMoments'))
import higher_graphs as hg

def generate(n,k):
    # Start with a k-cycle and its k outward spokes. Number all
    # subsequent vertices by increasing order of discovery.
    a=[set() for i in range(n)]
    for i in range(k):
        a[i]={(i-1)%k,(i+1)%k,k+i}
        a[i+k]={i}
    def search(v,seen,start):
        while v<seen and len(a[v])==3:
            v+=1
            start=v+1
        if v==n:
            yield hg.frozen(a)
            return
        if v==seen:
            return
        bad={v}
        for _ in range(k-2):
            bad |= {y for x in bad for y in a[x]}
        # If a pentagon has two adjacent outward neighbors,
        # we can permute its spokes to produce a square directly.
        if k==5 and v<10:
            bad.update(range(5,10))
        for w in range(max(start,v+1),min(seen+1,n)):
            if w in bad or len(a[w])==3:
                continue
            a[v].add(w); a[w].add(v)
            yield from search(v,max(seen,w+1),w+1)
            a[v].remove(w);a[w].remove(v)
    yield from search(k,2*k,k+1)

def eliminate(n):
    counts=Counter()
    classes={5:set(),6:set()}
    for k in (5,6):
        for a in generate(n,k):
            counts[k]+=1
            if k==5 and hg.direct(a):
                counts['direct']+=1
                continue
            classes[k].add(hg.canon(a)[0])
    print('vertices',n,'raw counts',counts,'remaining classes', {k:len(v) for k,v in classes.items()},flush=True)
    for a in classes[5]:
        # Require a path to a shorter cycle by swapping pentagon attachments.
        # Do not rely on the named g=6 calibrations here.
        assert hg.evaluate(tuple(sorted(hg.edges(a)))) == hg.hard(a)
    assert len(classes[6])==1
    a=next(iter(classes[6]))
    assert a not in hg.special
    val,perm,slope=hg.calibrate(n)
    assert hg.special[a]==val and slope
    print('girth-six result',n,val,'ports',perm,'slope',slope,flush=True)
    return val

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    assert not hg.special
    assert eliminate(14)==157036919740266730200321584
    assert eliminate(16)==-170913791915360461996175833192
