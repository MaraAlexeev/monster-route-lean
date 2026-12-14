"""A charge-two truncation. Standard library, exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / '../AxisMoments'))
from mixed_maximum import rhs, powers

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Every transverse energy is strictly between zero and one.
d = [76912,73865,1031,22652,5060,514,564,12048,1902,467,469,466,466,466]
I = range(len(d))
n, a, t = Q(11,12), Q(5,3), Q(1,6)
A, N = Q(13858,3), 196883
lo, hi = Q(-7,3), Q(155,3)
model="--global" in sys.argv
v = Q(1) if model else Q(15)
e = [Q(i+1,15) for i in I]
r = [x-t for x in e]
D, R = [1]+d, [a]+r
J = range(len(D))
assert min(e)>0 and max(e)<1 and min(d)>=466
def trace(k):
    return sum(x*y**k for x,y in zip(D,R))
assert [trace(k) for k in range(6)] == [
    N, 0, A*n, 899*a*n,
    Q(644,3)*a**2*n + Q(2050,9)*n**2,
    Q(175,3)*a**3*n + Q(1075,9)*a*n**2]
assert trace(7)-Q(7,4)*a*trace(6) == (
    -Q(637,54)*n**3*a-Q(2513,36)*n**2*a**3-Q(301,12)*n*a**5)
print("Scalar moments 0 to 5, adjusted seventh and strict transverse Hessian verified")

def solve(rows, nvars):
    for i in range(nvars):
        k = next(k for k in range(i,len(rows)) if rows[k][i])
        rows[i],rows[k]=rows[k],rows[i]
        rows[i] = [Q(x)/rows[i][i] for x in rows[i]]
        for l,z in enumerate(rows):
            if l!=i and z[i]:
                rows[l]=[x-z[i]*y for x,y in zip(z,rows[i])]
    assert all(not any(z) for z in rows[nvars:])
    return [z[nvars:] for z in rows[:nvars]]

# K is the bilinear form on spectral projectors, starting with the primary x line.
Z = range(4)
inverse = solve([[sum(d[i]*r[i]**(j+k) for i in I) for k in Z]+
                 [int(k==j) for k in Z] for j in Z],4)
def residual(i,j):
    if not i or not j:
        return Q(0)
    return int(i==j)*D[i]-D[i]*D[j]*sum(R[i]**k*inverse[k][l]*R[j]**l
                                       for k in Z for l in Z)
c0,c1 = (A-lo)/N,(899-lo)/(n*A)
y = [R[i]**2/n-lo*int(i==0)-c0-c1*a*R[i] for i in J]
y2 = sum(D[i]*y[i]**2 for i in J)
K = [[lo*int(i==j)*D[i] + D[i]*D[j]*(c0+c1*R[i]*R[j]+
     (hi-lo)*y[i]*y[j]/y2) + (v-lo)*residual(i,j) for j in J] for i in J]
assert K[0]==[b*u*u/n for b,u in zip(D,R)]
assert all(sum(K[i])==A*D[i] and sum(K[i][j]*R[j] for j in J)==
           899*R[i]*D[i] for i in J)
def rank_psd(S):
    S = [r[:] for r in S]
    rank = 0
    for i in J:
        assert S[i][i]>=0
        if not S[i][i]:
            assert not any(S[i])
        else:
            rank += 1
            for j in range(i+1,len(S)):
                h=S[j][i]/S[i][i]
                S[j]=[x-h*y for x,y in zip(S[j],S[i])]
            S[i]=[Q(0)]*len(S)
    return rank

for sign,k,rank in [(1,lo,11),(-1,hi,12)]:
    S=[[sign*(K[i][j]-k*D[i]*int(i==j)-D[i]*D[j]*
              ((A-k)/N+(899-k)*R[i]*R[j]/(A*n))) for j in J] for i in J]
    assert rank_psd(S)==rank
print("Both K bounds verified on all 15 projectors with transverse square sums zero")
M=[[K[i+1][j+1]-int(i==j)*d[i]*r[i]**2/n for j in I] for i in I]
T=list(combinations_with_replacement(I,3))
# Every unordered triple has a common positive baseline mass.
# The following indices in T carry further positive masses.
support = [
0,1,2,3,5,16,17,19,20,21,22,23,25,26,28,32,33,34,35,36,37,38,39,40,43,
45,49,50,52,53,54,55,56,57,58,59,62,63,64,65,66,67,68,70,71,72,73,74,76,
78,80,81,82,85,86,90,105,106,107,108,109,110,111,112,113,114,115,116,132,
142,151,152,160,166,168,170,173,174,175,178,179,182,183,184,185,186,187,
188,189,190,191,192,193,194,195,197,208,209,210,222,238,274,276,277,278,
279,280,281,282,283,284,285,305,319,321,322,324,367,448,477,479,480,481,
482,486,502,503,509,514]
stronger=model or "--base" not in sys.argv
if stronger:
    from higher import rhs_higher,coeff,additional
    support=additional
    extra=[rhs_higher(n,a,w,trace(6)) for w in r]
    annotations={(i,j,k):coeff(a,r[i],r[j],r[k]) for i in I for j in I for k in I}
if model:
    from mass import mu, coefficients
    assert len(coefficients)==len(T)
    support=[k for k,c in enumerate(coefficients) if c is None]
    q=len(support)
    assert q==185
else:
    q=len(support)+1
B=[rhs(z) for z in r]
def equation(value):
    return [Q(0)]*q+[value]
C={(i,j):equation(M[i][j]) for i in I for j in range(i+1)}
E={(i,l):equation(d[i]*B[i][l]) for i in I for l in [3,5]}
if stronger:
    E.update({(i,6+l):equation(d[i]*extra[i][l]) for i in I for l in range(5)})
def add_term(i,j,k,column,factor=Q(1)):
    if stronger:
        for l,beta in enumerate(annotations[i,j,k]):
            E[i,6+l][column]+=beta*factor
    if i>=j:
        C[i,j][column]+=factor
    E[i,3][column]+=r[j]*r[k]*factor
    E[i,5][column]+=r[j]**2*r[k]*factor
for w,triple in enumerate(T):
    for i,j,k in set(permutations(triple)):
        if model:
            if w in support:
                add_term(i,j,k,support.index(w))
            else:
                value=Q(coefficients[w]*d[i]*d[j]*d[k],10**14)
                add_term(i,j,k,-1,-value)
        else:
            add_term(i,j,k,0)
            if w in support:
                add_term(i,j,k,1+support.index(w))
u=[z[0] for z in solve(list(C.values())+list(E.values()),q)]
if model:
    assert min(u)>0
elif stronger:
    assert 257<u[0]<258 and min(u[1:])>10
else:
    assert 545<u[0]<546 and min(u[1:])>3400
W={}
for w,triple in enumerate(T):
    for indices in set(permutations(triple)):
        if model:
            i,j,k=indices
            W[indices]=(u[support.index(w)] if w in support else
                        Q(coefficients[w]*d[i]*d[j]*d[k],10**14))
        else:
            W[indices]=u[0]+(u[1+support.index(w)] if w in support else 0)
for i in I:
    for j in I:
        assert sum(W[i,j,k] for k in I)==M[i][j]
    for l,(p,z) in enumerate(powers):
        assert sum(r[j]**p*r[k]**z*W[i,j,k] for j in I for k in I)==d[i]*B[i][l]
assert min(W.values())>0
print("All 84 mixed equations verified. Every one of the 560 unordered masses exceeds",int(min(W.values())))
if stronger:
    for i in I:
        for l in range(5):
            assert sum(annotations[i,j,k][l]*W[i,j,k] for j in I for k in I)==d[i]*extra[i][l]
    print("All 70 additional sixth-, seventh- and eighth-order equations verified")
# Averaged Norton inequality for pairs of transverse blocks.
for i in I:
    for j in I:
        assert K[i+1][j+1]+int(i==j)*d[i]/3 <= d[i]*d[j]*(Q(1,3)+r[i]*r[j]/n)
assert max(abs(z)**2/n for z in r)<Q(13,20)
print("Block-averaged Norton and mean square tests verified")

if model:
    # Gaussian comparison certificate. Index i is the output block in w and sigma.
    w={}
    for (i,j,k),z in W.items():
        count=d[i]*(d[j]-int(i==j))*(d[k]-int(i==k)-int(j==k))
        assert count>=6*16000000
        w[i,j,k]=Q(1000001,1000000)*z/count
    bound=Q(81,10**7)
    assert max(w.values())<bound
    b={ (j,k):sum(d[i]*w[i,j,k]/mu[i] for i in I) for j in I for k in I }
    alpha=Q(89,100)
    for i,j,k in T:
        lhs=6*(mu[i]*b[j,k]+mu[j]*b[i,k]+mu[k]*b[i,j])
        rhs=(a*a/n)*(1-(r[i]*r[j]+r[j]*r[k]+r[k]*r[i])/a**2-2*r[i]*r[j]*r[k]/a**3)
        assert lhs < alpha**2*rhs
    delta_min_sq=min((a*a/n)*(1+z/a)**2*(1-2*z/a) for z in r)
    assert delta_min_sq>Q(49,100)
    assert 18*bound*21 < Q(56,1000)**2
    assert (1-alpha)*Q(7,10)>Q(56,1000)
    print("All 560 Gaussian comparison bounds and the strict margin verified")
    # Weighted transverse norm, checked by degree-three Bernstein coefficients.
    from mixed_maximum import mul, lagrange, dot
    from math import comb
    gamma=Q(6,25)
    C=Q(41,25)
    def certificate(z):
        delta2=(a*a/n)*(1+z)**2*(1-2*z)
        return (C*C*(1-gamma*z)**3-
                Q(26,25)*alpha**2*delta2-26*Q(56,1000)**2)
    nodes=[Q(i,3) for i in range(4)]
    step=Q(13,25*64)
    for j in range(64):
        values=[certificate(-Q(3,50)+(j+t)*step) for t in nodes]
        poly=[dot(values,col) for col in zip(*(lagrange(nodes,t) for t in nodes))]
        assert min(sum(Q(comb(k,i),comb(3,i))*poly[i] for i in range(k+1))
                   for k in range(4))>0
    assert min(r)/a==-Q(3,50) and max(r)/a==Q(23,50)
    assert a*a/n<Q(7,4)**2 and 1+gamma*Q(3,50)<Q(126,125)**2
    for z in [-Q(3,50),Q(23,50)]:
        along=Q(7,4)*(abs(z)+Q(1,268))
        across=C*Q(126,125)*(1-gamma*z)+Q(7,4)*Q(23,50)/268
        assert along**2+across**2<Q(169,100)**2
    print("Uniform mean-square bound verified for every projector of rank at least 268")
