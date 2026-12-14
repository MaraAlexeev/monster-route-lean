"""Independent test using the symmetric/alternating eigenspaces directly."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations_with_replacement
from math import comb, prod
from functools import lru_cache
import csv, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'free-points'))
import rank as original
from verify import det
if not __debug__: raise RuntimeError("Assertions required")
D=196884

@lru_cache(None)
def joint(t,factors):
    """Joint eigenvalues (flip, K, H), multiplicities on V1 tensor V1."""
    if not t: return Counter()
    r=Q(t,24)-1
    # Off-diagonal simple ideals and the abelian part.
    cross=(t*t-sum(original.info(n)[0]**2 for n,k in factors))//2
    eig=Counter()
    if not factors:
        eig[1,0,0]=comb(t+1,2)
        eig[-1,0,0]=comb(t,2)
    else:
        eig[1,0,0]=cross
        eig[-1,0,0]=cross
    for n,k in factors:
        d,h,*_=original.info(n)
        for e,b in original.spectrum(n).items():
            eig[1,Q(e,k),0]+=b
        for e,b in [(0,comb(d,2)-d),(-r,d)]:
            eig[1,e,0]-=b
            eig[-1,e,0]+=b
    eig[1,-2*r,0]-=1
    eig[1,-2*r,t]+=1
    assert min(eig.values())>=0 and sum(eig.values())==t*t
    return eig

@lru_cache(None)
def word(t,factors,m):
    return sum(b*(s+h+s*k)**(m-1)*(1+s-s*k)
               for (s,k,h),b in joint(t,factors).items())
def generate():
    examples=[(0,())]+[(t,tuple(f)) for t,f in original.load_rows()]
    for count in (0,1,2):
        for ns in combinations_with_replacement(range(2,14),count):
            left=14-sum(j+1 for j in ns)
            if left<0: continue
            for l in (range(1,left+1) if left else [0]):
                pads=[l]+[1]*(left-l) if left else []
                row=[Q(prod(word(t,f,m) for m in ns)*
                       prod(D+(3**j-1)*t for j in pads)) for t,f in examples]
                yield (ns,tuple(pads)),row

if __name__=='__main__':
    rows=dict(generate())
    chosen=original.pivots(rows)
    assert len(rows)==156 and len(chosen)==71
    sub=[rows[x] for x in chosen]
    exact=det(sub)
    assert exact
    print('Exact rational determinant nonzero on 71 columns.')
    for p in (65537,10**9+7):
        print('Genus 14 selected minor',p,exact.numerator*pow(exact.denominator,-1,p)%p)
    with Path(__file__).with_name("word14.csv").open("w",newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['word lengths','closed cycle lengths']+['N%02d'%i for i in range(71)])
        for (words,pads),v in zip(chosen,sub):
            w.writerow([' '.join(map(str,words)),' '.join(map(str,pads))]+v)
