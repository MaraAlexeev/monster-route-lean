"""Exact checks for Local.md. Run with Python 3 from any directory."""
from fractions import Fraction as F
d = F
cmin=d('7.943')
D=d('.0572')
r=d('.156')
assert 8*d('2.8084')**2>cmin**2
assert all(t-t*t/(4*cmin)>8-cmin for t in [D,16])
assert r*r*(3-3*r*r/4-4*r)>D
assert 2*r*r<d('.221')**2 and 3*r*r/2<d('.037')
assert D*4/5<d('.046')
assert 2-d('.037')-d('.5625')>d('1.4')
assert 1-d('.037')-4*d('.221')>0
assert 2-d('.037')-d('.8')>d('1.16')
assert d('1.5')-d('.037')-4*d('.221')>d('.57')
for A,B in [(4,4),(5,13),(6,6),(8,0),(13,13),(32,256),(4,32)]:
    alpha,beta=F(A,256),F(B,256)
    gamma=4*alpha/(1+alpha)
    k=4*alpha-2*gamma*alpha
    w=4*alpha+12*alpha**2-F(7,128)*(1-beta)-32*alpha**2/(1+alpha)
    assert d('1.4')>gamma
    bound=k-w/(d('1.4')-gamma)
    print(A,B,bound,float(bound))
    if (A,B)!=(4,32): assert bound>d('.0576')
    else:
        assert k-w/(d('1.16')-gamma)+d('.57')*d('.1')**2>d('.057')
        assert w<d('.1')**2 and d('1.16')-gamma>d('1.09')
        assert k+d('1.09')*d('.17')**2-d('.2')*d('.17')>d('.057')
def positive(a,b,c): return a>0 and 4*a*b>c*c
k=d('3.97')
Z=d('.17')
T=d('.1')
assert positive(k-2-4*Z-F(3,2)*Z*Z, k/2-F(3,2)*T*T, 2+d('.023')+8*T+3*Z*T)
for r in (0,1,2,F(13,23)):
    sq=(1-r)**2+F(5,14)*(3+r)**2+F(90,7)*r*(1-r)
    assert sq==F(1270,161)-F(23,2)*(r-F(13,23))**2
assert F(1270,161)>F('2.8084')**2
print('Passed')
