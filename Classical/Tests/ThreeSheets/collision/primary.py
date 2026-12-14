"""Exact arithmetic for the primary probe, over the rationals."""
from fractions import Fraction as F
from math import prod
from itertools import combinations

zeros=(-5,-3,2)
poles=(-2,3,5)
fiber=(-1,0,1)
def A(t):return prod(t-i for i in zeros)
def B(t):return prod(t-i for i in poles)
def P(t):return -12*(t**4-14*t*t+5)
def d(t):return F(P(t),B(t)**2)
def s(k):
    return sum(1/(d(i)*d(k)*(i-k)**2)**2 for i in zeros)
def C(k,l):
    return F(1,(A(k)*B(l))**4)/(d(k)*d(l))**6
for t in range(8):
    assert A(t)==t**3+6*t**2-t-30
    assert B(t)==t**3-6*t**2-t+30
    assert P(t)==(3*t**2+12*t-1)*B(t)-A(t)*(3*t**2-12*t-1)
assert all(A(k)==-B(k)!=0 for k in fiber)
assert all(P(x)!=0 for x in zeros+poles+fiber)
assert all(C(k,l)==C(l,k)>0 for k,l in combinations(fiber,2))
r={k:0 for k in fiber}
for k,l in combinations(fiber,2):
    w=C(k,l)*(s(k)-s(l))
    r[k]-=w
    r[l]+=w
print("Third fiber derivatives", [d(k) for k in fiber])
print("Three extra pair weights", [s(k) for k in fiber])
print("Residues after symmetrizing",r)
print("Numerator of the residue sum, linear then constant",r[1]-r[-1],-r[0])
assert sum(r.values())==0 and any(r.values())
assert F(-r[0],r[1]-r[-1])==F(905,306)
assert P(F(-905,306))!=0
# Independent explicit Ward test. Omit only the common product of the six
# inverse-squared coordinate factors at zeros and poles. Use target f+1 at k,l.
from itertools import permutations
from collections import defaultdict
coeff=defaultdict(F)
blocks=0
for left in permutations(zeros):
    for right in permutations(poles):
        for k,l,m in permutations(fiber):
            blocks+=1
            normalizer=1/(d(left[0])**2*d(k)**8*d(l)**6)
            value=0
            for sign,x,y in [(1,k,l),(-1,l,k)]:
                pairs=[(t,x) for t in left]+[(t,y) for t in right]+[(left[0],k)]
                G=F(sign,prod((v-w)**4 for v,w in pairs))*normalizer
                value+=G
                for v,w in pairs:
                    coeff[v,2]+=2*G
                    coeff[w,2]+=2*G
                    coeff[v,1]-=4*G/(v-w)
                    coeff[w,1]+=4*G/(v-w)
            assert value==0
assert blocks==216
assert all(value==0 for (x,j),value in coeff.items() if j==2)
assert all(coeff[k,1]==48*d(k)*F(B(k),A(k))*r[k] for k in fiber)
for a in zeros+poles:
    eps=1 if a in zeros else -1
    assert coeff[a,1]==48*eps*sum(r[k]/(a-k) for k in fiber)
print("All 216 assignments have zero initial amplitude. Direct Ward residues agree at all nine marks.")
print("The extra linear factor is proportional to 306 t + 905. No critical point is its zero.")
