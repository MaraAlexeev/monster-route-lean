# SPDX-License-Identifier: Apache-2.0
"""Exact reference check of the top-block argument for eleven-slot transfer."""
from local_support import average, chars, L, P, powers
from schur_check import residual, inner, p, r, Q, weight, n, b, spectrum


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    x=chars[L]
    assert average(P,x,x)==average(P,[x[i] for i in powers[2]])==1
    lower=[]
    for i,j in [(0,0),(1,0),(2,0),(3,0),(4,0),(0,1),(1,1),(2,1)]:
        v=residual([a**i*c**j for a,c in zip(p,r)],lower)
        assert inner(v,v)>0
        lower.append(v)
    q=residual([1]+[0]*8,lower)
    q=[w/q[0] for w in q]
    assert inner(q,q)==Q(1,L)
    gamma=L*weight([w*w*(Q(a,1024)-Q(1,192)) for w,a in zip(q,p)])
    assert gamma==Q(49,384)
    assert n-gamma==Q(15,128)
    gap=b-max(u for u in spectrum if u!=b)
    assert gap==Q(35,24) and spectrum[b]==1
    assert gap*(1-gamma/n)==Q(525,752)
    print("Normalized squared norms of Y and A",gamma,n-gamma)
    print("Lower bound on c",gap*(1-gamma/n))


if __name__=='__main__':
    main()
