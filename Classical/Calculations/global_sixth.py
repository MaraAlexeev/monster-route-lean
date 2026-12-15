# SPDX-License-Identifier: Apache-2.0
"""Two mixed sixth identities from the four primary trace laws.
Run with python3 -B global_sixth.py. Integer contractions and rational arithmetic.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'AxisMoments'))
from higher_graphs import close
from independent_hexagon import D as dim
from fractions import Fraction as Q
from itertools import product



# Work first on the full twofold tensor product, then insert (1-flip)/2.
# One rung of the ladder stands for K_D + I with D_i = sqrt(3) F_i.
# Each rung is followed by one two-rail letter. X = F_x.
# I = ||x||^2 I, T = X (either rail), U = F_{x*x} (either rail),
# D = X^2 (either rail), E = X (both rails), M = xx^t (either rail).
def ladder(word,rungs,rails,flip):
    k=len(word)
    g=[]
    v=2*k
    leaf=-1
    for i,letter in enumerate(word):
        if rungs[i]:
            g.append((2*i,2*i+1))
        if letter=='I':
            g.append((leaf,leaf-1))
            leaf-=2
        for j in (0,1):
            x=2*i+j
            y=(x+2)%(2*k)
            if flip and i==k-1:y^=1
            if letter=='I' or (j!=rails[i] and letter!='E'):
                g.append((x,y))
            elif letter=='M':
                g.extend([(x,leaf),(y,leaf-1)])
                leaf-=2
            elif letter=='U':
                g.extend([(x,v),(v,y),(v,v+1),(v+1,leaf),(v+1,leaf-1)])
                leaf-=2
                v+=2
            else:
                assert letter in 'TDE'
                for _ in range(2 if letter=='D' else 1):
                    g.extend([(x,v),(v,leaf)])
                    x=v;v+=1;leaf-=1
                g.append((x,y))
    assert -5<=leaf<=-2
    return g

def gaussian_trace(word):
    # Expand every projector as (K_D+I)/846. Include the coefficients
    # of the two transports and the adjoint product M = W_x W_x^*.
    k=len(word)
    factor=Q(1,2*846**k)*Q(141,26)**(word.count('T')+word.count('U'))*282**word.count('M')
    d=word.count('T')+2*(word.count('E')+word.count('D')+word.count('U'))
    assert d%2==0
    factor/=3**(d//2)
    total=0
    for rs in product((0,1),repeat=k):
        for rails in product(*[(0,) if a in 'EI' else (0,1) for a in word]):
            for flip in (0,1):
                g=ladder(word,rs,rails,flip)
                for i in (2,3,4):
                    j,l=sorted({2,3,4}-{i})
                    # The same index is used on each pair of leaf stubs.
                    # These metric vertices are suppressed in close().
                    def paired(v):
                        return v if v>=0 else 100+int(-v in (j,l))
                    total+=(1-2*flip)*close([(paired(a),paired(b)) for a,b in g])
    return total*factor

def main():
    assert __debug__
    basis=['I','U','TT','M','D','E']
    rows=[
        [(21296876,0),(0,0),(5750004,0),(61008,0),(Q(140908144,141),0),(Q(4295980,141),0)],
        [(0,5750004),(0,3204036),(0,64728),(0,Q(9698412,47)),(0,-Q(683240,47))],
        [(3635388,2166048),(1312,69132),(Q(121484968,423),Q(17021794,141)),(Q(4914916,141),-Q(238556,47))],
        [(19024,3036),(Q(1724296,423),Q(392122,141)),(-Q(150880,141),Q(6020,47))],
        [(Q(8433811684,178929),Q(446657677,59643)),(Q(94416440,59643),-Q(9423790,19881))],
        [(Q(8620988,19881),Q(392932,6627))]]
    gram={}
    for i,a in enumerate(basis):
        for j,b in enumerate(basis[i:]):
            u,v=rows[i][j]
            # Verify only the integrated value here. The independent
            # open ladder calculation verifies both coefficients.
            expect=dim*(u*(dim+2)+v*Q(2*13858,3))
            gram[a,b]=gram[b,a]=actual=gaussian_trace(a+b)
            assert actual==expect,(a,b,expect,actual)
            print(a,b,actual)
    for vector in ((-25,-17,-5,-Q(121,3),564,0),(1,5,-7,29,0,564)):
        for a in basis:
            assert sum(gram[a,b]*z for b,z in zip(basis,vector))==0
    print('All 21 contractions and both Gaussian null vectors passed.')

if __name__=='__main__':main()
