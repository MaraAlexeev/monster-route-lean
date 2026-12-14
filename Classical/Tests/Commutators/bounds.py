"""Check arithmetic for the moments, interpolation and the seven-variable cases."""
from fractions import Fraction as Q
from itertools import product
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
lo,hi=-Q(1,47),Q(11,35)
assert 6+30*hi**2 < 9
assert 3*hi<1 and 18*hi**3 < 1
mid=(lo+hi)/2
t=(hi-mid)/(1-mid)
assert mid==Q(241,1645) and t==Q(23,117)
assert 432*t**5<1 and 288*hi**5 == Q(46382688,52521875)<1
def coefficients(n,h):
    poly=[1]
    for i in range(n):
        last=1+int(i>=h)
        poly=[sum(poly[max(0,j-last):j+1]) for j in range(len(poly)+last)]
    return poly
for h in range(3,7):
    f=coefficients(7,h)
    assert f==f[::-1] and sum(f)==2**h*3**(7-h)
    assert len(f)-1==14-h
    print(h,'quadrics, dimension',sum(f),'layers',f)
assert coefficients(7,4)[-2:]==[7,1]
for a,b,c in product([0,1,8],repeat=3):
    def T(i,j,k):
        return i*(17-i-(j+k-5)**2)
    live=not (T(a,b,c) or T(b,a,c) or T(c,a,b))
    assert live==(sorted([a,b,c]) in ([0,0,0],[0,1,1],[0,8,8],[1,1,8]))
print("Interpolation, counts and allowed triples verified")

# In the new trace estimate, clear the radial line before squaring.
R=Q(94,3)
n=564
def spectral_cubic(x):
    return x*(x-1)*(x-8)
def indicator(j,x):
    v=Q(1)
    for i in [0,1,8]:
        if i!=j:
            v*=Q(x-i,j-i)
    return v
def remainder(x):
    return 8-x-sum((8-j)*indicator(j,x)**2 for j in (0,1,8))
# Polynomial identity of degree at most four. Five distinct inputs suffice.
v2=remainder(2)/spectral_cubic(2)
v3=remainder(3)/spectral_cubic(3)
for x in (0,1,8,2,3,R):
    assert remainder(x)==spectral_cubic(x)*(v2+(v3-v2)*(x-2))
assert remainder(R)+sum((8-j)*indicator(j,R)**2 for j in (0,1,8))==8-R
assert 6*(R-8)==140
for e,top in ((3,-4),(5,-100),(6,-148)):
    assert 6*((8-16)*e+R-8)==92-48*(e-1)==top
for r in range(4,7):
    upper=2 if r==4 else 3
    assert r-1>upper
assert 16*3**3*t**5 < 1 and 3*t==Q(23,39)<1
assert 576*t**5<1 and 36*t**3<1
assert [sum(coefficients(8,h)) for h in [6,7]]==[576,384]
assert [len(coefficients(8,h))-1 for h in [6,7]]==[10,9]
print('Weighted trace, seven-variable wedge ranks, and interpolation checks passed')
