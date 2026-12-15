# SPDX-License-Identifier: Apache-2.0
"""Rational enclosures and contraction constants for Quadrics.md."""
from fractions import Fraction as Q

d, r = 196883, 842609326
A = Q(13858,3)
mu = Q(d+1+r,d+1)


def quantities(t):
    alpha, beta = Q(11,852)/t**2, Q(11,82)/t
    u, v = 1/(1+d*alpha**2), 1/(2+A*beta**2)
    return alpha, beta, u, v


def check():
    # alpha and beta decrease with t, u and v increase.
    ahi, bhi, ulo, vlo = quantities(Q('1.37'))
    alo, blo, uhi, vhi = quantities(Q('1.38'))
    assert ulo+d*vlo < mu < uhi+d*vhi
    assert Q('.074') < ulo-vhi and uhi-vlo < Q('.079')
    assert 0 < vlo-uhi*ahi and vhi+uhi*ahi < Q('.024')
    assert ((A/2+Q(7,6)*(1+d)-Q(8,41)*A-Q(5,213))/54)==Q(r,d)
    assert (d-1)*Q(1,3)-A==61008
    assert 61008*d==564*21296876
    # (name, transpose parity, K, M, lower bound, upper bound, alternating contraction)
    for name, eps, k, m, low, high, alt in [
        ('slices',1,Q(899),A,47,49,3720),
        ('G',1,Q(155,3),0,'.31','.34',-52),
        ('other symmetric',1,Q(-7,3),0,0,'.01',2),
        ('L',-1,Q(845,3),0,'3.5','3.7',-282),
        ('other skew',-1,Q(-1,3),0,0,'.02',0)]:
        base=((m+k)/2+Q(7,6)-eps*(Q(8,41)*k+Q(5,213)))/54
        bounds=[base+eps*(u*a**2+v*b**2*k)
                for u in (ulo,uhi) for a in (alo,ahi)
                for v in (vlo,vhi) for b in (blo,bhi)]
        assert Q(low)<min(bounds)<=max(bounds)<Q(high)
        assert m-k-Q(1,3)==alt
        print(name, 'in',low,high, 'and Lie contraction',alt)
    assert Q(845,3) < A/2
    print('All rational inequalities and block values check.')


if __name__=='__main__':
    assert __debug__
    check()
