# SPDX-License-Identifier: Apache-2.0
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'AxisMoments'))
from math import factorial
from fractions import Fraction as Q
from itertools import permutations
from independent_hexagon import tree,cycle,projection
from higher_graphs import close,calibrate
def seven():
    forest=[
        tree((1,2,3))+[(-4,-5),(-6,-7)],
        tree((1,2),(3,),(4,5))+[(-6,-7)],
        tree((1,2),(3,4))+[(2,-5),(2,-6),(2,-7)],
        tree((1,2),(3,),(4,),(5,),(6,7)),
        [(0,1),(0,2),(0,3),(1,4),(1,-1),(4,-2),(4,-3),
         (2,-4),(2,-5),(3,-6),(3,-7)]
    ]
    fork = cycle(list(range(6))) + [(i,-i-1) for i in range(5)]+[(5,6),(6,-6),(6,-7)]
    ring = cycle(list(range(7))) + [(i,-i-1) for i in range(7)]
    return forest+[fork,ring]
def inner(left,right):
    total = 0
    def slot(v): return v if v>=0 else 30-v-1
    l=[(slot(a),slot(b)) for a,b in left]
    for sigma in permutations(range(7)):
        def permuted(v):return v+10 if v>=0 else 30+sigma[-v-1]
        total += close(l+[(permuted(a),permuted(b)) for a,b in right])
    t = sum(len({v for edge in graph for v in edge if v>=0}) for graph in (left,right))
    return Q(total, factorial(7)*3**(t//2))
def find():
    print('calibration',calibrate(14))
    graphs=seven()
    mat=[[None]*7 for _ in range(7)]
    for i in range(7):
        for j in range(i+1):
            mat[i][j]=mat[j][i]=inner(graphs[i],graphs[j])
        print('row',i,*mat[i][:i+1])
    p,e=projection([r[:6] for r in mat[:6]],mat[-1][:6],mat[-1][-1])
    print('answer',*p,'error',e)
    assert e==0
    return p

def spectral(p,c):
    from mixed_maximum import mul,dot
    a=2-c/6
    n=c*(24-c)/48
    t=c/12
    F=[196883,0,Q(13858,3)*n,899*a*n,
        Q(644,3)*a*a*n+Q(2050,9)*n*n,
        Q(175,3)*a**3*n+Q(1075,9)*a*n*n]
    forest=[n**3*a,n**2*a**3,n**2*a**3,n*a**5,n*a**5]
    # X is shifted before the primary trace. After removal of the line
    # its transverse eigenvalues are exactly h_i.
    Z=Q(5,2)+7*c/24-Q(26,15)
    U=[t-Q(4,15),1]; V=[t-Q(3,5),1]
    P=mul([t,1],[1-t,-1],[Z-t,-1],U,U,V,V)
    assert P[7]==1 and P[6]==-a*p[-1]
    return dot(F,P)+dot(forest,p)-sum(v*a**i for i,v in enumerate(P))
def check_spectral(p):
    from mixed_maximum import dot,lagrange,mul
    expected=[-Q(637,54),-Q(91,3),-Q(1421,36),-14,-Q(133,12),Q(7,4)]
    assert p==expected
    c0=Q(26,5)
    q=[0,Q(1426334,16875),Q(395197,6750),Q(1545601,54000),Q(7667,1125),
        Q(20069,21600),Q(77,720),Q(5,768)]
    for s in range(8):
        val=spectral(p,c0+s)
        assert val==-dot([s**k for k in range(8)],q)
    nodes=[Q(0),Q(4,15),Q(3,5),Q(1)]
    from gap import spectral as first_five
    M=[v/16**i for i,v in enumerate(first_five(c0)[3])]
    masses=[dot(M,lagrange(nodes,y)) for y in nodes]
    assert masses==[986,Q(1233468,11),70876,Q(141752,11)]
    print('Exact charge certificate and endpoint',*masses)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    check_spectral(find())
