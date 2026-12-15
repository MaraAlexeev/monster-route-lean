# SPDX-License-Identifier: Apache-2.0
"""Vary the first exponent and check all prime supports. See Crayon.md.
Default recomputes all 845 orders for the five orbit representatives.
--read reuses the five saved tables for a quick witness-only verification.
"""
from pathlib import Path
from itertools import combinations
from sys import argv
from mmgroup import MM
from crayon import start, SEED, OGG, primes, version
here=Path(__file__).resolve().parent
U,X,H=MM(SEED),MM('t',1),MM('p',43549632)
D=range(13)
I=[U**i for i in D]
def word(a,i,j,e=1):
    y=X**e
    return I[a]*y*I[i]*y*I[j]*y
def table(a):
    path=here/f'sensitivity-{a}.txt'
    original=[list(map(int,line.split())) for line in path.read_text().splitlines()]
    assert len(original)==13 and all(len(r)==13 for r in original)
    if '--read' not in argv:
        assert [[word(a,i,j).order() for j in D] for i in D]==original
    return original

def witnesses(a,T,e=1):
    # For g^n=1, moving the dot by g^(n/q) forces q to divide its period.
    hits=set()
    for i in D:
        for j in D:
            n=T[i][j]
            for q in primes([n]):
                if q not in hits and start*(word(a,i,j,e)**(n//q))!=start:
                    hits.add(q)
    assert hits==set(primes(sum(T,[])))
    print('X exponent',e,'first U exponent',a,'missing',sorted(set(OGG)-hits),flush=True)
    return hits==set(OGG)

def cuts(T):
    def support(pts):
        return frozenset(primes([T[i][j] for i,j in pts]))
    lines=[[(i,(a*i+b)%13) for i in D] for a in D for b in D]
    lines += [[(i,j) for j in D] for i in D]
    sets=[support(line) for line in lines]
    assert max(map(len,sets))==12
    pairs=sum(s|t==set(OGG) for s,t in combinations(sets,2))
    assert pairs==7
    print('Maximum on one line 12. Number of winning pairs',pairs)
    straight=[(12,k) for k in D]
    sloped=[(k,(3*k-1)%13) for k in D]
    assert support(straight+sloped)==set(OGG)
    print('i=-1', [T[i][j] for i,j in straight])
    print('j=3i-1', [T[i][j] for i,j in sloped])
    assert max(map(max,T))<11*13 and len([q for q in OGG if q>=11])==11
    print('At least eleven cells required')

def main():
    assert version('mmgroup')=='1.0.8'
    assert U**H==U**3 and X**H==X and H**3==MM()
    print('H conjugates U to U^3 and fixes X')
    assert (U*X).order()==70
    good,reverse=[],[]
    for a in [0,1,2,4,7]:
        T=table(a)
        if a==1:
            dot=[list(map(int,l.split())) for l in (here/'trits.txt').read_text().splitlines() if len(l.split())==13]
            assert len(dot)==13
            diffs=[(i,j,dot[i][j],T[i][j]) for i in D for j in D if dot[i][j]!=T[i][j]]
            assert diffs==[(2,10,6,12),(8,4,6,12)]
            print('Dot vs order',diffs)
            cuts(dot)
        for m in ([1,3,9] if a else [1]):
            b=(a*m)%13
            inv=pow(m,-1,13)
            full=[[T[(inv*i)%13][(inv*j)%13] for j in D] for i in D]
            if witnesses(b,full):
                good.append(b)
            # U^(-b) X^-1 U^i X^-1 U^j X^-1 is a cyclic shift of W_b(-j,-i)^(-1).
            rev=[[full[(-j)%13][(-i)%13] for j in D] for i in D]
            if witnesses((-b)%13,rev,-1):
                reverse.append((-b)%13)
    assert good==[1,3,9] and sorted(reverse)==[4,10,12]
    print('All fifteen primes precisely at',good,'and for X inverse at',sorted(reverse))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    main()
