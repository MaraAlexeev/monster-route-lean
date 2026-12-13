# SPDX-License-Identifier: Apache-2.0
"""Exact coefficient check for the saturation argument. Run with python3 -B."""
from fractions import Fraction as F
from collections import Counter
triangle=899
fourth=2*F(496,3)-116
fifth=((F(89,3),'12345'),(4,'14325'),(-22,'15324'))
metric=((F(185,9),'12345'),(F(10,3),'13245'))
def terms(word):
    # Identify the two copies of y, classify tree and metric contributions.
    out=Counter()
    for shift in range(5):
        p='-'+word[shift:]+word[:shift]
        for c,seq in fifth:
            x,u,m,v,z=[p[int(k)] for k in seq]
            if x+u=='yy' or v+z=='yy':
                out['L on '+m]+=c
            else:
                out['beta squared']+=c
        for c,seq in metric:
            x,u,m,v,z=[p[int(k)] for k in seq]
            if x+u=='yy':
                out['norm squared']+=c
    out['beta squared']+=-2*fourth+triangle
    return dict(out)
def check():
    coeffs=terms('yzyta')
    print('Separated copies of y:',coeffs)
    assert coeffs=={'L on z':-22,'L on t':4,'L on a':4,
                    'norm squared':F(10,3),'beta squared':542}
    c=coeffs['norm squared']/14
    d=coeffs['beta squared']/14
    assert c==F(5,21) and d==F(271,7)
    assert 4*c*d>36
    print('closure constants',c,d,'squared critical value >=',4*c*d)
    print('Adjacent copies of y:',terms('yyzta'))
    A=F(13858,3)
    assert 899+(A-899)/196883<900<A/5
    print('Every nonzero slice has rank >= 6.')
if __name__=='__main__':
    check()

from math import comb
p=[F(2050,9)-F(13858,3),899-F(1075,9),1+F(644,3),-1-F(175,3),-1,1]
shift=[sum(p[i]*comb(i,k)*6**(i-k) for i in range(k,6)) for k in range(6)]
assert shift==[F(15424,9),F(23180,9),F(3275,3),F(830,3),29,1]
print('Shifted difference',shift)
