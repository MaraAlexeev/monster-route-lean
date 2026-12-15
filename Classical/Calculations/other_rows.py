# SPDX-License-Identifier: Apache-2.0
"""Check the remaining weight rows in OtherRows.md at index 13."""
from fractions import Fraction as Q
from math import comb, prod
from itertools import product

def moment(c):
    return [4371,279*c,19*c+17*c*c,5*c+3*c*c+c**3]

def candidates(K,M):
    """Enumerate integrally. Interpolate first d weights from d moments."""
    d=len(M)
    V=K[:d]
    R=[]
    for i in V:
        L=[Q(1)]
        for j in V:
            if j!=i:
                L=[(b-a*j*j)/(i*i-j*j) for a,b in zip(L+[0],[0]+L)]
        R.append([sum(a*b for a,b in zip(L,M))]+[-sum(a*k**(2*j) for j,a in enumerate(L)) for k in K[d:]])
    H=[]
    for t in product(*[range(1+int(M[-1]//k**(2*(d-1)))) for k in K[d:]]):
        w=[x+sum(y*v for y,v in zip(V1,t)) for x,*V1 in R]
        if all(i>=0 and i%1==0 for i in w):
            values=list(map(int,w))+list(t)
            assert all(sum(x*k**(2*j) for x,k in zip(values,K))==m for j,m in enumerate(M))
            H.append(dict((k,x) for k,x in zip(K,values) if x))
    return H

def convert(M):
    return [sum(comb(i,j)*240**j*M[j] for j in range(i+1)) for i in range(len(M))]

def run():
    D=Q(392,17)
    for t,j in [(17,12),(10,14)]:
        u=Q(t*t,1020)
        F=3+2*(6*u-1)**2/(21*u*(1+u))
        gamma=1-3*D/(28*F*(1+u))
        assert 4*j*(j+1)*gamma==240
    d=Q(7,10); r=Q(17,10)
    Y={Q(2,5):51,Q(1,10):833,Q(1,15):918,Q(4,15):135,Q(7,5):1,Q(0):1}
    R=[x-sum(h**i*a for h,a in Y.items()) for i,x in enumerate(moment(r))]
    mixed=[moment(d)[1]-Q(833,10),17*d*r-Q(833,100),d*r*(1+r)-Q(833,1000)]
    high=[(v-Q(3,80)*w)/(Q(7,16)-Q(3,80)) for v,w in zip(mixed,R)]
    assert high==[52,Q(17,4),Q(85,64)]
    assert convert(high)==[52,1072,78592]
    for off in [0,1]:
        K=[k for k in range(1,17) if k%2==off and k not in (12,13,14,15)]
        H=candidates(K,convert(high))
        assert H==([] if off else [{4:51,16:1}])
        print('high',K,H)
    low=[v-51*16**i-256**i for i,v in enumerate(convert(R))]
    L=candidates([2,4,6,8,10,16,18],low)
    print('low count',len(L),'example',L[0])
    assert len(L)==28 and {4:1785,8:595} in L

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    run()
