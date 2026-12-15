# SPDX-License-Identifier: Apache-2.0
"""The hidden signs in LineRigidity.md. Uses only fromflag and NumPy."""
from collections import Counter
import fromflag as f

def main():
    if not __debug__:
        raise RuntimeError('Use ordinary Python with assertions enabled.')
    pair_end, end=552,49128
    turn=list(map(int,f.perm))
    back={k:i for i,k in enumerate(turn)}
    def orbit(i):
        out=[]
        for j in range(13):
            out.append(i)
            i=turn[i]
        assert i==out[0]
        return out
    hidden={i for i in range(end) if max(orbit(i))<end}
    assert len(hidden)==156 and sum(i<pair_end for i in hidden)==6

    def group(i):
        if i<pair_end:
            return range(i%276,552,276)
        if i<end:
            z=i-(i-pair_end)%64
            return range(z,z+64)
        # A singleton is in a triple with two tensor symbols, never hidden.
        return [i]
    def characters(i):
        q=f.short[i][0]
        return tuple(f.mul(q,f.point(k))==f.mul(f.point(k),q) for k in (1,3,9,2))
    counts=Counter()
    edges=set()
    for base in range(pair_end,end,64):
        block=set(group(base))
        assert any(pair_end<=back[a]<end for a in block-hidden)
        old=sorted(block & hidden)
        counts[len(old)]+=1
        assert len(old)<=4 and len(set(map(characters,old)))==len(old)
        if not old:
            continue
        moved={turn[i] for i in block}
        # Find a b in this transported octad that misses the hidden set
        # under the original action. All octad coefficients are nonzero.
        for i in old:
            h=turn[i]
            if len(moved.intersection(group(h),hidden))==1:
                assert any(pair_end<=b<end and hidden.isdisjoint(group(b)) for b in moved)
                # If h is a pair, a is its off-diagonal matrix. Otherwise
                # choose any visible octad symbol in its original block.
                assert h<pair_end or not set(group(h))<=hidden
                edges.add((i,h))
    assert counts=={0:648,1:90,2:12,4:9}
    print('Hidden labels in an octad, by frequency:',counts)
    assert len(edges)==144
    cycles={min(orbit(i)) for i in hidden}
    assert len(cycles)==12
    free=0
    for i in cycles:
        C=orbit(i)
        assert len(set(C))==13
        assert sum((h,turn[h]) in edges for h in C)==12
        if min(C)<pair_end:
            assert sum(h<pair_end for h in C)==1
            assert sum((h,turn[h]) in edges and turn[h]>=pair_end for h in C)==11
        free+=min(C)>=pair_end
    assert free==6
    print('144 links, twelve paths of length twelve and six free signs.')

def pairs():
    rotations=[list(map(int,orbit)) for orbit in zip(*[steps(i) for i in range(552)])]
    seen=set()
    for image in rotations[1:]:
        for i in range(276):
            x,y=image[i],image[i+276]
            assert (x>=49128)==(y>=49128) and max(x,y)>=552
            if x>=49128:
                seen.add(i)
    missing=set(range(276))-seen
    assert missing=={1,7,50}
    both=sorted(missing | {i+276 for i in missing})
    inverse=rotations[-1]
    blocks=set()
    for i in both:
        assert any(f.mul(f.short[i][0],f.point(k))!=f.mul(f.point(k),f.short[i][0])
                   for k in (1,3,9))
        q=inverse[i]
        assert 552<=q<49128
        start=q-(q-552)%64
        blocks.add(start)
        assert any(552<=f.perm[h]<49128 for h in range(start,start+64))
    assert len(blocks)==6
    print('273 pairs simultaneously visible. Six hidden symbols in six distinct shifted octads.')

def steps(i):
    for j in range(13):
        yield i
        i=f.perm[i]

if __name__=='__main__':
    main()
    pairs()
