# SPDX-License-Identifier: Apache-2.0
"""Necessary arithmetic under the proposed tangent form tests. The indexing
convention is g+n=11. No geometric input is inferred by the program."""
from functools import lru_cache
from typing import NamedTuple
class Child(NamedTuple):
    cost: int
    both: int
    pair: tuple
@lru_cache(None)
def replacement(other,k,tests):
    for a in range(k//2+1):
        p=2+a,2+k-a
        if solve(tuple(sorted(other+p)),tests) is not None:
            return Child(k,a,p)
    return None
@lru_cache(None)
def solve(b,tests=(1,2,3)):
    n=len(b)
    d=sum(b)-(22 if n==1 else 24)
    if d<0:return None
    if n==5:return ()
    if n==4:
        ks=[max(0,20-sum(b)+z) for z in b]
        if sum(sorted(ks)[-2:])>d: return None
        return tuple(Child(k,0,(2,2+k)) for k in ks)
    for a in range(d//3+1) if n in tests else (0,):
        steps=[]
        budget=d-a
        for i in range(n):
            other=b[:i]+b[i+1:]
            for k in range(budget+1):
                q=replacement(other,k,tests)
                if q is not None and (n not in tests or q.both<=a):
                    steps.append(q)
                    budget-=k
                    break
            else:break
        if len(steps)==n:return tuple(steps)
    return None
def path(b,g,seen=None):
    if seen is None:seen=set()
    if b in seen:return
    seen.add(b)
    res=solve(b,g)
    if res:
        print(b,sum(b)-(22 if len(b)==1 else 24),[i.pair for i in res])
        for i,z in enumerate(res):path(tuple(sorted(b[:i]+b[i+1:]+z.pair)),g,seen)
if __name__=='__main__':
    for g,want in zip([(),(1,),(1,2),(1,2,3)], (61,70,74,78)):
        first=next(b for b in range(22,110) if solve((b,),g) is not None)
        assert first==want
        print('Jet constraints enabled at n =',g,'first allowed b',first)
        if g==(1,2,3):
            assert solve((first,),g)[0].pair == (6,50)
            path((first,),g)
