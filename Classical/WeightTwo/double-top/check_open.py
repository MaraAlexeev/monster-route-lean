"""Verify the single-weight current-trace measurement on all 71 examples."""
from pathlib import Path
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement
from genus_weyl import datum, rows, rank

D = 196884
def trace(data, n):
    t, _, moments = data
    lam=F(t,12)-2
    tr = [F(t*t),0,t*lam**2,-t*lam**3/4]+moments
    return (sum(comb(n,k)*tr[k] for k in range(n+1))
      + (1-lam+t)**n - (1-lam)**n
      + ((-1)**n-1)*(t*(t-1)//2+t*((1-lam/2)**n-1)))

def cols(g):
    result=[]
    for t, _, M in examples:
        v=[]
        for chain in (0,1,2):
            for nodes in combinations_with_replacement(range(1,min(14,g-1)),chain):
                m=g-sum(n+2 for n in nodes)
                if m<0: continue
                x=F(1)
                for n in nodes: x*=trace((t,None,M),n)
                if m==0:v.append(x)
                for k in range(1,m+1):
                    v.append(x*(D+(3**k-1)*t)*(D+2*t)**(m-k))
        result.append(v)
    return result

if __name__=='__main__':
    examples=[(0,{},[F(0)]*10)]+[datum(r) for r in rows]
    for g in range(12,18):
        mat=cols(g)
        print(g,len(mat[0]),rank(mat,1_000_000_007))
