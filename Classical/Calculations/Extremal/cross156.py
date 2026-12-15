# SPDX-License-Identifier: Apache-2.0
"""Exact certificate for Cross156.md. Run python3 -B cross156.py.

Local dependency: Classical/AxisMoments/{higher_graphs,independent_hexagon}.py.
The graph evaluator uses sqrt(3) times the primary cubic. No exceptional graph
value is loaded or computed by calibration. Outer coefficients are rational.
"""
from collections import Counter
from fractions import Fraction as Rat
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       'AxisMoments'))
from higher_graphs import D, close, special, hard

def projection(a, b, c, d, v, space):
    """Orthogonal projections in ordered two-index coordinates."""
    assert space in ('L', 'N')
    for i, j, sign in ((c,d,1),(d,c,-1)):
        if space == 'N':
            yield Rat(sign,2), [(a,i),(b,j)]
            sign = -sign
        yield Rat(sign,1692), [(a,i),(b,j)]
        yield Rat(sign,1692), [(a,v),(i,v),(v,v+1),(b,v+1),(j,v+1)]

def diagram(a,b,c,d,v,letter):
    """Index 8 is shared x. The other leaves are H_ab and K_cd."""
    if letter == 'A':
        return [(a,v),(c,v),(8,v),(b,d)]
    assert letter == 'J0'
    return [(a,v),(c,v),(v,v+2),(b,v+1),(d,v+1),(v+1,v+2),(8,v+2)]

def gram(first,second,space):
    edges = diagram(0,1,2,3,10,first)+diagram(4,5,6,7,13,second)
    total = Rat(0)
    counts = Counter()
    for r,g in projection(0,1,4,5,20,'N'):
        for s,h in projection(2,3,6,7,22,space):
            graph = edges+g+h
            deg = Counter(i for edge in graph for i in edge)
            assert set(deg.values()) <= {2,3}
            cost = sum(v == 3 for v in deg.values())
            assert cost <= 10
            counts[cost] += 1
            total += r*s*close(graph)
    # Each unscaled F in A or J0 costs 1/sqrt(3). Projectors already
    # have the correct scaled weights. Divide the x-sum by dim P.
    exponent = 1 + (first == 'J0') + (second == 'J0')
    return total / D / (3**exponent), counts

def check(space):
    counts = Counter()
    vals = []
    for left,right in [('A','A'),('A','J0'),('J0','J0')]:
        z,c = gram(left,right,space)
        counts.update(c)
        vals.append(z)
    aa,aj,jj = vals
    det = aa*jj-aj**2
    print('N x',space,'Gram/d', *vals)
    print('Term counts by cubic vertices',dict(sorted(counts.items())))
    print('determinant',det)
    if space == 'L':
        assert vals == [Rat(1432709330,6627),Rat(667642547780,19881),
                        Rat(311121427265480,59643)]
        assert aa > 0 and det == 0 and aj/aa+Rat(2,3) == 156
        r = Rat(2,3)-156
        residual = jj+2*r*aj+r*r*aa
        assert residual == 0
        print('Squared norm of J-156A divided by d',residual)
    else:
        assert det == Rat(19345872497530932072720,2209)
        assert det > 0
        print('The two tensors are independent on N x N.')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    assert D == 196883 and not special
    check('L')
    check('N')
    assert not special
    print('Hard graph classes visited',hard.cache_info().misses)
    print('All checks passed.')
