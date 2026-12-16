# SPDX-License-Identifier: Apache-2.0
"""Right-action checks for the affine and finite models of Lines.md."""
if not __debug__:
    raise RuntimeError("Enable assertions")

from itertools import permutations, combinations

def act(t,w,S):
    for x in w:
        t=S[x](t)
    return t
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def scale(n,a): return tuple(n*x for x in a)
def std(n):return [tuple(int(i==j) for i in range(n)) for j in range(n)]
S={0:lambda v:(1-v[1],1-v[0],v[2],v[3]),1:lambda v:(v[1],v[0],v[2],v[3]),3:lambda v:(v[0],v[1],v[3],v[2]),9:lambda v:(v[0],v[1],-v[3],-v[2]),'M':lambda v:(v[0],v[2],v[1],v[3])}
Z=(0,)*4; ks=(0,1,3,9)
roots={0:(1,1,0,0),1:(1,-1,0,0),3:(0,0,1,-1),9:(0,0,1,1)}
cent={0:Z,1:(2,0,0,0),3:(1,1,1,-1),9:(1,1,1,1)}
def linear(v,w):return add(act(v,w,S),neg(act(Z,w,S)))
E={}
for i in ks:
    for a,b,c in permutations(set(ks)-{i}):
        e=E[i]=(a,'M',b,c)*3
        for v in [Z]+std(4):
            assert act(v,e,S)==add(cent[i],neg(v))
            assert act(v,(e+(i,a))*2,S) in [add(v,scale(j,roots[i])) for j in (2,-2)]
        assert linear(roots[1],('M',1,i,'M')) in [roots[i],neg(roots[i])]
for v in [Z]+std(4):
    for i in ks[1:]:
        assert act(v,(E[0]+E[i])*2,S)==add(v,scale(2,cent[i]))
        assert add(roots[0],roots[i])==cent[i]
    assert act(v,sum((E[i] for i in ks),()),S)==add(v,(2,0,0,2))
assert linear(roots[1],('M',0,1,3))==(-1,0,0,-1)
print('Affine D4, 24 leaf orderings, all centers, translations and conjugations passed')


# Finite D5 across two lines.
def sw(i,r=1):
    def f(v): return v[:i-1]+(r*v[i],r*v[i-1])+v[i+1:]
    return f
F={'H':sw(1),'k':sw(2),'M':sw(3),'a':sw(4),'b':sw(4,-1)}
def flips(w):return [j for j,x in enumerate(act((1,)*5,w,F),1) if x<0]
assert flips('ab')==[4,5]
assert flips('MabM')==[3,5]
assert flips('akMabMka')==[2,4]
for a,b,c in permutations('kab'):
    w=(a+'M'+b+c)*3
    assert flips(w)==[2,3,4,5]
    for j,v in enumerate(std(5)):
        assert act(v,w,F)==(neg(v) if j else v)
assert act(std(5)[0],'kH',F)==std(5)[1]
assert act(std(5)[0],'Hk',F)==std(5)[2]
print('Finite D5, all 6 orderings, flips and conjugated indices passed')


# Cyclic plane and pencils.
V=set(range(13));lines=[{(i+j-1)%13 for j in ks} for i in V]
assert all(len(l&r)==1 for l,r in combinations(lines,2))
assert all(i in l for i,l in enumerate(lines))
for i in V:
    pencil=[l for l in lines if i in l]
    assert len(pencil)==4
    assert set.symmetric_difference(pencil[0],pencil[1])^pencil[2]^pencil[3]==V-{i}
print('All line intersections, transported indices and pencil masks passed')
