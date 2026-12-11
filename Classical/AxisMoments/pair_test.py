# SPDX-License-Identifier: Apache-2.0
"""Cubic certificate for a perpendicular pair. No suborbit sizes needed."""
from fractions import Fraction as Q

d=196883
n=Q(47,192)
b=Q(23,12)
A=Q(13858,3)
pairs=[(256,256),(32,256),(0,256),(13,13),(4,4),(8,0),(4,32),(6,6),(5,13)]

def test(p,r):
    return Q((p-4)*(r+3-(p-9)**2),8)

def main():
    if not __debug__:raise RuntimeError("Enable assertions")
    values=[test(*pair) for pair in pairs]
    assert values==[-1913625,-945,-89,0,0,1,0,0,0]
    m=Q(16,3)
    c2=n/d
    c3=b*c2/A
    # The non-radial primary eigenvalues are shifted by -1/24.
    eig=[b,Q(-1,24),Q(11,24),Q(1,48)]
    dims=[1,96255,4371,96256]
    assert sum(dims)==d
    assert sum(t*w for t,w in zip(eig,dims))==0
    assert sum(t*t*w for t,w in zip(eig,dims))==A*n
    signs=[1,1,1,-1]
    # Coefficient of a slice in the weighted sign average.
    assert Q(512,7)*(899-Q(5,12)*A/b-Q(35,3))*c3==-Q(128,29025581)
    T=sum(i*j for i,j in zip(dims,signs))
    TF=sum(i*j*k for i,j,k in zip(dims,signs,eig))
    assert (T,TF)==(4371,Q(-12032,3))
    p2=m*m+1024**2*c2*n
    p3=m**3+3*m*1024**2*c2*n+1024**3*c3*b*n
    r=m+1024*c2*T
    pr=m*r+1024**2*c3*TF
    expectation=(-p3+22*p2-150*m+312+pr-4*r)/8
    assert expectation==Q(328903,29025581)
    print("Nine values",*values)
    print("Mean test value", expectation)
    print("Lower bound on the probability of type 4A",float(expectation))
    # Two moments without the cubic do not suffice for this pair-table test.
    # Seek masses on the diagonal and types 4B,5A,6A alone.
    from check_axes import solve
    cols=[(1,p,p*p,t) for p,t in (pairs[j] for j in (0,6,7,8))]
    masses=solve(list(zip(*cols)),[1,m,p2,r])
    assert min(masses)>0
    print("Control masses",*masses)

if __name__=="__main__":main()
