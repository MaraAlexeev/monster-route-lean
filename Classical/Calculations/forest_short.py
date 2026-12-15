# SPDX-License-Identifier: Apache-2.0
"""Independent enumeration with pairs of moving points and a ten-point K3 test."""
from math import comb
from collections import Counter
from itertools import product, combinations_with_replacement as cwr, chain

def partitions(n, length, cap=7):
    if not n:
        yield (2,) * length
    elif length and n <= cap * length:
        for a in range(1, min(n, cap)+1):
            for tail in partitions(n-a, length-1, a):
                yield (a+2,) + tail

def pencil(t, S):
    opts = [cwr(range(1+d//2),m) for d,m in Counter(S).items()]
    upper = 10**6
    for seq in product(*opts):
        K = tuple(chain.from_iterable(seq))
        if 34-t-2*sum(K)>13:
            continue
        cost=4*(104-2*t)
        for i,(d,k) in enumerate(zip(S,K)):
            h=max(2,16-2*d)
            cost+=k*(12-2*h)+(4-h)*comb(k,2)
            for j in range(i):
                h2=6 if S[j]+d>=11 else 3
                cost+=k*K[j]*(4-h2)
        upper=min(upper,cost)
    return upper

if __name__ == '__main__':
    worst=[]
    for t in range(2,15):
        L=list(partitions(t,17-t))
        assert all(len(S)==17-t and sum(S)==34-t for S in L)
        assert len(L)==len(set(L)) and len(L)>0
        worst.append(max(pencil(t,S) for S in L))
    assert not list(partitions(15,2))
    print('Four times the worst degrees',worst)
    assert max(worst)<4*81
