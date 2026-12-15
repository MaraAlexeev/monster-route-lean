# SPDX-License-Identifier: Apache-2.0
"""Check the grade-five identity by Gaussian contraction of the squared operator norm."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from fourth_action import proj, close, Q, dim
from itertools import product

def skew(a,b,c,d,v):
    for i,j,k in [(c,d,1),(d,c,-1)]:
        yield Q(k,1692),[(a,i),(b,j)]
        yield Q(k,1692),[(a,v),(i,v),(b,v+1),(j,v+1),(v,v+1)]
def piece(letter,i):
    a,b,c,d=range(4*i,4*i+4)
    v=10+10*i
    x,y=50+2*i,51+2*i
    if letter=='I': yield Q(1),[(a,c),(b,d),(x,y)]
    if letter=='U': yield Q(1,3),[(a,v),(c,v),(v,v+1),(x,v+1),(y,v+1),(b,d)]
    if letter=='M': yield Q(1),[(a,x),(c,y),(b,d)]
    if letter=='D': yield Q(1,3),[(a,v),(x,v),(v,v+1),(v+1,y),(v+1,c),(b,d)]
    if letter=='E': yield Q(1,3),[(a,v),(x,v),(v,c),(b,v+1),(v+1,y),(v+1,d)]
    if letter in ('A','P'):
        # (XH, Pi XK), with X=F_x.
        for coeff,edges in (proj if letter=='A' else skew)(v,b,v+1,d,v+2):
            yield coeff/3,edges+[(x,v),(v,a),(y,v+1),(v+1,c)]
def pair(l,r):
    n=0
    for (a,e),(b,f),(c,g),(d,h) in product(piece(l,0),piece(r,1),proj(0,1,4,5,30),proj(2,3,6,7,32)):
        base=e+f+g+h
        for m in [51,52,53]:
            u,v=sorted({51,52,53}-{m})
            n+=a*b*c*d*close(base+[(50,m),(u,v)])
    return n/dim
if __name__=='__main__':
    assert __debug__
    co={'I':Q(4,3),'U':12,'M':-Q(1278,41),'D':-54,'E':54,'P':Q(1081,27)*4,'A':-36}
    gram={}
    for i,l in enumerate(co):
        for r in list(co)[i:]:
            gram[l,r]=gram[r,l]=pair(l,r)
        print(l,flush=True)
    for l in co:
        print(l, sum(co[r]*gram[l,r] for r in co))
    print('Squared Gaussian norm / dim',sum(co[r]*co[l]*gram[l,r] for l in co for r in co))
    assert all(sum(co[r]*gram[l,r] for r in co)==0 for l in co)
    print('All seven residual scalar products vanish.')
