# SPDX-License-Identifier: Apache-2.0
"""Exact check of the fifth relation in ComplexSearch.md."""
from fractions import Fraction as Q
from itertools import product

def tree(word, b, t, s):
    # Evaluate insertion of v on a single variable or the complementary pair.
    # d represents V^j d formally with variable s. z and the paired output
    # z*(V^j d) have actual eigenvalue t, so moving V from y is legal.
    weight = {'v': b, 'd': s, 'z': t, 'y': t}
    def merge(x,y):
        if x=='v': return weight[y],y
        if y=='v': return weight[x],x
        return 1,({'z','d','y'} - {x,y}).pop()
    a,p=merge(*word[:2])
    c,q=merge(*word[-2:])
    if len({p,q,word[2]})==3:
        assert set([p,q,word[2]])=={'d','y','z'}
        return a*c
    # If one of the merged pairs was two different test variables,
    # what remains is that variable's complement and one v.
    u=[x for x in (p,q,word[2]) if x!='v']
    assert len(u)==2 and u[0]==u[1]
    return a*c*weight[u[0]]

def row(b,t,s,n):
    # b is used only for an outer vv pair. In the general formula, b*s
    # records F_(v*v) on d, while b*t records its scalar action on W.
    out=[0,0,0]
    for i in range(5):
        w=('vzvdy'*2)[i:i+5]
        for j,perm in enumerate(['12345','14325','15324']):
            out[j]+=tree(''.join(w[int(k)-1] for k in perm),b,t,s)
    assert out==[3*t*t+2*s*t, s*s+(b+t)*s+b*t+t*t, 2*t*t+b*t+t*s+s*s],out
    f=Q(89,3)*out[0]+4*out[1]-22*out[2]+Q(10,3)*n
    # The two fourth trace orders vzdy,zvdy yield 496/3 (t+t)
    # minus 116s, and 496/3 (t+s) minus 116t.
    fourth=Q(496,3)*(3*t+s)-116*(s+t)
    val=f-t*fourth+t*t*899
    assert val==-18*s*s+(4*b-8*t)*s+568*t*t-18*b*t+Q(10,3)*n
    return val

for b,t,s,n in product(range(3),repeat=4):
    row(b,t,s,n)
b=Q(82,5)
n=-Q(2343,25)
assert Q(10,87)*n+Q(788,29)==b
for s in range(3):
    assert row(b,1,s,n)==-18*(s-1)*(s-Q(11,5))
    assert row(b,0,s,0)==-18*s*s+4*b*s
print("Fifth columns, both fourth traces and both exceptional polynomials checked.")

# In the exceptional case, check the global trace cancellation and
# the factorization on the two subquotients.
k=568-18*b+Q(10,3)*n
assert k==-Q(198,5)
assert -18*Q(13858,3)*n + k*196883 == -14*b*b-8*b+k == -Q(98406,25)
for s in range(3):
    assert 18*s*s+(8-4*b)*s-k == 18*(s-1)*(s-Q(11,5))
print("Trace cancellation and subquotient polynomial checked.")

# Distinguish F_(u*u) on d from (F_u)^2 on d, without stationarity.
from collections import Counter

def column(word):
    left,mid,right=word[:2],word[2],word[3:]
    if 'uu' in (left,right):
        return 'Y' if mid=='d' else 'mu'
    power=0
    for pair in (left,right):
        if 'u' in pair:
            power+=int('d' in pair)
        elif mid=='u':
            power+=int('d' not in pair)
    return ['lambda2','lambdaV','V2'][power]

cols=[Counter(),Counter(),Counter()]
for i in range(5):
    w=('uzudy'*2)[i:i+5]
    for j,o in enumerate(['12345','14325','15324']):
        cols[j][column(''.join(w[int(k)-1] for k in o))]+=1
assert cols==[dict(lambda2=3,lambdaV=2),
              dict(lambda2=1,lambdaV=1,V2=1,mu=1,Y=1),
              dict(lambda2=2,lambdaV=1,V2=1,mu=1)]
print("All cyclic terms checked with the two quadratic operators kept separate.")

# Projector normalization and cyclic control in ThirdSolution.md.
assert (1-92)*(1+2)*(1-22)==5733
assert 48**2*Q(1,4)-2*48*Q(1,4)+12==564
assert Q(13858,3)*564 > 2*150*92**2
assert 196883%7==1 and (196883-1)//12==16406
print("Ising projector normalization and one-block threshold checked.")
