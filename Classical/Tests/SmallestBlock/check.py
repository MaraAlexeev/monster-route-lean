# SPDX-License-Identifier: Apache-2.0
# Arithmetic for the conditional bounds in README.md. Python 3.9+, standard library.
# The eleven row identities and spectral windows are hypotheses.
"""Fixed-point intervals, scaled by 10^80. All rounding goes outward."""
from fractions import Fraction
from math import prod
from itertools import combinations_with_replacement
SCALE=10**80
class Box:
    __slots__=('l','r')
    def __init__(self,x,r=None):
        if r is None:
            if type(x) is Box:self.l,self.r=x.l,x.r
            else:
                p=Fraction(x)
                self.l=(SCALE*p.numerator)//p.denominator
                self.r=-((-SCALE*p.numerator)//p.denominator)
        else:self.l,self.r=x,r
        assert type(self.l) is type(self.r) is int and self.l<=self.r
    def __add__(self,y):
        if not isinstance(y,Box):y=Box(y)
        return Box(self.l+y.l,self.r+y.r)
    __radd__=__add__
    def __neg__(self):return Box(-self.r,-self.l)
    def __sub__(self,y):return self+-y
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        if not isinstance(y,Box):y=Box(y)
        vals=(self.l*y.l,self.l*y.r,self.r*y.l,self.r*y.r)
        return Box(min(vals)//SCALE,-((-max(vals))//SCALE))
    __rmul__=__mul__
    def reciprocal(self):
        assert self.l*self.r>0
        return Box(SCALE**2//self.r,-((-SCALE**2)//self.l))
    def __truediv__(self,y):return self*Box(y).reciprocal()
    def __rtruediv__(self,y):return self.reciprocal()*y
    def __pow__(self,n):
        assert n>=0
        return prod([self]*int(n),start=Box(1))

    def widen(self, radius):
        return Box(self.l-radius, self.r+radius)


if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

# The first center is the charge. The next five are positive energies.
centers = [
    "0.9999042257377272603286",
    "0.0373481284751109666802",
    "0.1127118870317873667270",
    "0.4107316848066872014585",
    "0.6045361971365108548534",
    "0.8575669207561412592927",
]
C, *positive = [Box(s).widen(SCALE//10**20) for s in centers]
H = [Box(0), *positive]
dims = [16320, 106913, 62014, 8613, 2800, 222]
A = Fraction(13858, 3)
t, n, a = C/12, C*(24-C)/48, 2-C/6
tr6 = a**6 + sum(d*(w-t)**6 for d,w in zip(dims,H))


def tr_rows(n,a,r):
    # Primary pair traces, before removing the x line.
    # In order: 1, Z, Z^2, D, ZD, Z^2D, D^2, ZD^2, D^3
    # Z = lambda_j + lambda_k, D = (lambda_j - lambda_k)^2.
    u=(496*a*r+148*r**2)/3+965*n/9
    v=-116*a*r+992*r**2/3+40*n/3
    return [A,1798*r,2*(u+v),2*(u-v),
        308*(a*a*r-r**3)/3+310*n*(a+r)/9,
        (74*a**3*r+32*a*r**3-106*r**4)/3+(76*a*a*n+232*a*n*r-46*n*r*r)/9+154*n*n/27,
        (50*a**3*r+280*a*a*r*r-656*a*r**3+326*r**4)/3+52*a*a*n/9+96*a*n*r+538*n*n/27-862*n*r*r/9,
        (11*a**4*r+91*a**3*r*r-164*a*a*r**3+32*a*r**4-26*n*r**3)/3
        +(13*a**3*n-166*a*n*r*r)/9+28*a*a*n*r+(152*a*n*n+50*n*n*r)/27+10*r**5,
        (a**5*r+79*a**4*r*r)/6+5*a**4*n/18+92*a**3*n*r/9-4*a**3*r**3+20*a*a*n*n/9
        +26*a*a*n*r*r-160*a*a*r**4/3+56*a*n*n*r/3-644*a*n*r**3/9+200*a*r**5/3
        +250*n**3/81-500*n*n*r*r/27+320*n*r**4/9-68*r**6/3]


def third(C,h):
    t=C/12;a=2-2*t;n=C*(24-C)/48;r=h-t
    third=7*C**3/192+307*C*C*h/432-437*C*C/216-119*C*h*h/36-94*C*h/9+73*C/9-7*h**3/3+140*h**2/3+448*h/3
    zz=496*a*r/3+148*r*r/3+965*n/9
    return third+3*t*zz+3*t*t*899*r+t**3*A-r*r/n*((a+t)**3+h**3)


def seventh(n,a,r):
    # Coefficient of the quadratic variation in the seventh trace identity.
    p=a*r+2*r*r
    c=(-Fraction(637,54)*(2*a+3*r)*n**2-Fraction(91,3)*n*(a**3+2*a*a*r+4*a*r*r+4*r**3)
       -Fraction(1421,36)*n*(5*a*a*r+4*a*r*r)
       -14*(2*a**3*p+2*a*a*p*r+p*p*r)
       -Fraction(133,12)*(a**3*p+4*a*r*r*p+2*a**4*r+4*a*a*r**3))
    return Fraction(2,7)*c + r*tr6/(2*n)


def homogeneous(k,u,v):
    return sum(u**j*v**(k-j) for j in range(k+1))


def column(i,y,z):
    s, d = y+z, (y-z)**2
    u, v, r = y-t, z-t, H[i]-t
    return [1,s,s*s,d,s*d,s*s*d,d*d,s*d*d,d**3,
            (y**3+z**3)/2, homogeneous(5,u,v)-(a+r)*homogeneous(4,u,v)]


def rhs(i):
    # Shift the first nine pair polynomials by 2t in the sum variable.
    # Remove the two ordered entries on the radial line.
    r = H[i]-t
    b = tr_rows(n,a,r)
    for k in (2,5):
        b[k] += 4*t*b[k-1]+4*t*t*b[k-2]
    for k in (1,4,7):
        b[k] += 2*t*b[k-1]
    radial = column(i,a+t,H[i])
    out = [b[k]-2*r*r/n*radial[k] for k in range(9)]
    return out+[third(C,H[i]),seventh(n,a,r)-2*r*r/n*radial[10]]


def certify(i, weights, pair, factor, lower, sign):
    def score(values):
        assert len(values)==len(weights)==11
        return sum(w*x for w,x in zip(weights,values))/10**8

    pairs = [(0,i)]+list(combinations_with_replacement(range(1,6),2))
    for j,k in pairs:
        limit = Box(int((j,k)==pair))*factor
        value = score(column(i,H[j],H[k]))
        assert (sign*(limit-value)).l > 0, (i,j,k)
    assert (sign*(score(rhs(i))-Box(lower))).l > 0
    print("Passed all 16 pair comparisons and the bound at input",i)


L = sum(H)
rho = L-(10+15*t)/6
assert (12*rho/5-H[2]).l > 0 and (H[3]-12*rho/5).l > 0
assert all((H[5]-L+1+2*t+h/3-Box("0.013")).l>0 for h in positive)
assert sum(dims)+2==196884
certify(1, [-117008,19847171,-292330536,225164815,-3391001389,
            -1018440704,-149208389,7177607637,-5002896549,7344556319,2843674929],
        (3,3), 1, "12.504", 1)
certify(3, [-2172402,42711843,-197068051,-1180617906,7726098697,
            -5347371789,-10571701240,4135706361,5917016626,1787976283,234535494],
        (1,3), Fraction(1,2), "495", -1)
k = dims[1]-(dims[5]*(dims[5]+1)//2-1)
lost = (990*222*1000)//12504
assert k==82161 and k-lost==64585 and k*12504>1037*990*1000
print("At least",k,"independent matrices before compression and",k-lost,"after.")
