# SPDX-License-Identifier: Apache-2.0
"""Independent open checks for the three transport traces and the endpoint bound.
Run with python3 -B global_seven.py after global_sixth.py.
"""
from global_sixth import ladder, Q, product
from independent_hexagon import fold, short_cycle, rules, cycle
from collections import Counter
from math import comb

def plus(out,table,c):
    for k,v in table.items():out[k]+=v*c

def open_value(edges):
    # At degree <=4, metric pairings on the input x contribute ||x||²,
    # the cubic tree f(x) and the quartic tree ||x*x||² are tagged by
    # the number of their cubic vertices. Work with sqrt(3)f internally.
    s,g=fold(edges)
    if not s:return {}
    g=[(a,b) for a,b in g if b>=0]
    if not g:return {0:s}
    leaves=sorted(Counter(b for a,b in g if a<0).values())
    if len(g)==3 and leaves==[3]:return {1:s}
    if len(g)==5 and leaves==[2,2]:return {2:s}
    path=short_cycle(g)
    assert len(path)<=4
    for a,b in cycle(path):g.remove((min(a,b),max(a,b)))
    def slot(i):return path[-i-1] if i<0 else i+100
    out=Counter()
    for desc,c in rules[len(path)].items():
        plus(out,open_value(g+[(slot(a),slot(b)) for a,b in desc]),s*c)
    return out

def val(word):
    k=len(word)
    factor=Q(1,2*846**k)*Q(141,26)**(word.count('T')+word.count('U'))*282**word.count('M')
    d=word.count('T')+2*(word.count('U')+word.count('D'))
    out=Counter()
    for rs in product((0,1),repeat=k):
        for js in product(*[(0,) if a=='I' else (0,1) for a in word]):
            for flip in (0,1):
                plus(out,open_value(ladder(word,rs,js,flip)),1-2*flip)
    return {i:factor*a*Q(3)**((i-d)//2) for i,a in out.items() if a}

def traces():
    assert val('I')=={0:21296876}
    assert val('T')=={}
    assert val('TT')=={0:5750004}
    # 5 T_x² = 564 D - 25 I_x - 17 U - 121 M / 3.
    coeff={'D':Q(564,5),'I':-5,'U':-Q(17,5),'M':-Q(121,15)}
    v=Counter();w=Counter()
    for a,ca in coeff.items():
        plus(v,val('T'+a),ca)
        for b,cb in coeff.items():
            plus(w,val(a+b),ca*cb)
    assert dict(v)=={1:3204036},v
    assert dict(w)=={0:3635388,2:2166048},w
    print('Open trace checks through four passed.')

def residual(c,k):
    t=Q(c,12)
    a=2-2*t
    u=3*t*(2-t)
    X=[196883,0,13858*u/3,899*a*u,644*a*a*u/3+2050*u*u/9]
    T=[21296876,0,5750004*u,3204036*a*u,3635388*u**2+2166048*a*a*u]
    return [sum(comb(i,j)*((3*t)**(i-j)*T[j]-(t+2)**(i-j)*X[j]) for j in range(i+1))+(t+2+a)**i+k*2**i for i in range(5)]

def det(c,k):
    a,b,d,e,f=residual(c,k)
    return a*d*f-a*e*e-b*b*f+2*b*d*e-d**3

def bernstein_test(lo,hi,k):
    # Prove negativity throughout by expanding (1+z)^6 det((lo+hi*z)/(1+z),k).
    y=[(1+i)**6*det((lo+hi*i)/(1+i),k) for i in range(7)]
    coeff=[Q(0)]*7
    for i,yi in enumerate(y):
        p=[yi]
        for j in range(7):
            if j!=i:
                p=[(a-j*b)/(i-j) for a,b in zip([0]+p,p+[0])]
        coeff=[u+v for u,v in zip(coeff,p)]
    assert all(u<0 for u in coeff)
    print('All seven transformed coefficients negative at',hi,'for k =',k)

def moment_test():
    bernstein_test(Q(1,2),Q(7,10),1568)
    bernstein_test(Q(1,2),Q(70337,100000),0)
    assert det(Q(7,10),1569)>0
    assert det(Q(70338,100000),0)>0
    a,b,d,e,f=residual(1,0)
    assert a>0 and a*d>b*b and det(1,0)>0
    j,k,l=6*b-d,6*d-e,6*e-f
    assert j>0 and j*l>k*k
    print('At charge 1 both moment matrices are strictly positive.')

if __name__=='__main__':
    traces()
    moment_test()
