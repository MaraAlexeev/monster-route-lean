# SPDX-License-Identifier: Apache-2.0
"""Exact small checks for the cyclic examples. Run with python3 -B."""
from collections import Counter
from fractions import Fraction

sizes = {
    3: (4, 7, (26873, 26880), (26874, 26879)),
    4: (8, 15, (71565, 71565), (71566, 71564)),
}
def power_mod(t,k):
    a=1
    for _ in range(t):
        a <<= 1
        if a >> k:
            a ^= 1 | 2 | (1<<k)
    return a

def edge(i,a,k,n):
    return tuple(sorted((i%n,(i+a)%n,(i+k*a)%n)))

def small_test(k,a,p):
    # Direct local incidence and diagonal signs on the two edge families.
    n=p*100
    triples={edge(i,b,k,n) for b in (1,a) for i in range(n)}
    counts=Counter(tuple(sorted((u,v))) for i,j,h in triples for u,v in ((i,j),(j,h),(h,i)))
    assert len(triples)==2*n and set(counts.values())=={1}
    s=[1]+[0]*(k-1)
    for i in range(n-k):
        s.append(s[i]^s[i+1])
    assert all(not (s[i]^s[j]^s[h]) for i,j,h in triples)
    assert edge(0,-1,k,n) not in triples

def check():
    assert sum(sum(v[2]) for v in sizes.values())==196883
    assert len({n for v in sizes.values() for n in v[3]})==4
    for k,(a,p,ref,cand) in sizes.items():
        assert sum(ref)==sum(cand)
        assert all(n%p==0 for n in ref) and all(n%p!=0 for n in cand)
        assert {power_mod(t,k) for t in range(p)}==set(range(1,1<<k))
        assert p==(1<<k)-1 and power_mod(p,k)==1
        assert a & (a-1)==0
        off={b*d for b in (1,a) for d in (1,k-1,k)}
        assert len(off)==6 and max(off)<=32
        nmin=min(ref+cand)
        assert nmin>k*a*2236
        assert sum(d*d for d in off)<=1690
        assert Fraction(20*1690,nmin*nmin)<Fraction(8,64*64)
        adj=off|{-d for d in off}
        off_count=Counter(x-y for x in adj for y in adj if x!=y)
        assert max(off_count.values())<11
        print('k',k,'scale',a,'period',p,'min size',nmin,
              'max local span',max(off),'max common neighbors',max(off_count.values()),
              'guaranteed agreement',(nmin-1)//max(off))
        small_test(k,a,p)
    print('All integer and incidence checks passed.')
if __name__=='__main__':
    check()
