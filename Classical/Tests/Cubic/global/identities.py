# SPDX-License-Identifier: Apache-2.0
"""Additional mixed rows, including the sixth power of the energy difference."""
from mixed_trace import Q,check,specialized
from collections import Counter
def polynomials():
    # With both primary-line terms INCLUDED, these are the row values of
    # z^4-z^3w, z^4-z^2w^2, z^5-3z^4w+2z^3w^2, (z-w)^6 .
    p=specialized(6,True)
    q=specialized(6)
    s={k:-v for k,v in specialized(7).items()}
    t=Counter(specialized(8))
    # A seventh trace with x*x in one ordinary slot specializes to a times that trace.
    for (i,j,k),v in s.items():t[i,j+1,k]-=7*v
    return p,q,s,t

def forests(n,a,r):
    return [sum(v*n**i*a**j*r**k for (i,j,k),v in p.items()) for p in polynomials()]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    check(6,True)
    check(6)
    check(7)
    check(8)
    for poly in polynomials():print('row coefficients (powers of n,a,r)',dict(poly))

def extra(n,a,r,d,ts2):
    """Optional numerical search helper. The exact check above does not import NumPy."""
    import numpy as np
    def mu(j,k):
        return np.array([j**4-j**3*k,j**4-j**2*k**2,j**5-3*j**4*k+2*j**3*k**2,(j-k)**6])
    h=np.array([sum(float(v)*n**i*a**j*r**k for (i,j,k),v in p.items()) for p in polynomials()])
    u=h-(mu(a,r)+mu(r,a))*r**2/n
    W=np.zeros((len(u),len(r),len(ts2)))
    for I,J,K in ts2.transpose(1,2,0):
        W[:,I,np.arange(len(ts2))]+=mu(r[J],r[K])/6
    return W.transpose(1,0,2),u.T*d[:,None]
