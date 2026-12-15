# SPDX-License-Identifier: Apache-2.0
"""Independent exact checks for the reconstruction draft. Use python3 checks.py.
No external dependencies. This tests finite calculations, not existence or uniqueness."""
from fractions import Fraction as Q
from math import comb, prod, factorial
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without -O to enable assertions.")

def powers(d, k):
    return sum(t**k for t in d)

@lru_cache(None)
def full(d, r):
    """Full trace on B from the diagonal primary rules. Pad d with zeros."""
    v = d + (0,)*(24-len(d))
    mu = Q(sum(v),24)
    z = [t-mu for t in v]
    p2, p3, p4, p5 = (powers(z,i) for i in range(2,6))
    # y = z*z in the primary space
    norm, triple = p2/2, p3
    y = [2*t*t-p2/12 for t in z]
    y2, yzy = powers(y,2)/2, sum(a*b*b for a,b in zip(z,y))
    traces = [196884,0,4620*norm,900*triple,216*y2+228*norm**2,
              60*yzy+120*norm*triple]
    assert traces[4] == 432*p4+39*p2**2
    assert traces[5] == 240*p5+40*p2*p3
    return sum(comb(r,k)*(2*mu)**(r-k)*traces[k] for k in range(r+1))

def residual(d, r):
    return full(d,r)-sum((a+b)**r for i,a in enumerate(d) for b in d[i:])

@lru_cache(None)
def mixed(d,r,j):
    """Interpolate Tr (L_D + t L_I)^(r+j) after removing the known corner."""
    k = r+j
    co = Q(0)
    for i in range(k+1):
        poly = [1]
        denom = 1
        for b in range(k+1):
            if b == i:
                continue
            denom *= i-b
            poly = [a-b*c for a,c in zip([0]+poly,poly+[0])]
        co += Q(poly[j],denom)*residual(tuple(t+i for t in d), k)
    return co/comb(k,j)

def corner(n):
    d = (2,-1,-1)+(0,)*(n-3)
    e = (1,1,-1,-1)+(0,)*(n-4)
    def c(r):
        return Q(1,prod(n+2*i for i in range(r)))
    c2,c3 = 2*c(2),8*c(3)
    def fourth(z):
        return c(4)*(48*powers(z,4)+12*powers(z,2)**2)
    def separate(j):
        a,b = fourth(d),powers(d,4)
        f,g = fourth(e),powers(e,4)
        x,y = mixed(d,4,j),mixed(e,4,j)
        return (x*g-b*y)/(a*g-b*f),(a*y-f*x)/(a*g-b*f)
    if n==3:
        # trace on the commutator [L_Y,L_X] before corner subtraction
        # X=S12, Y=P1-P2, X.Y=0, (X.X,Y.Y)=4. Mixed law through four.
        xxyy = 166*4+52
        xyxy = -116*4+52
        t4 = Q(xxyy-xyxy,4)-(1**2+2**2)
        assert t4==277
        s4 = (mixed(d,4,0)-t4*powers(d,4))/fourth(d)
    else:
        s4,t4 = separate(0)
        s4h,t4h = separate(1)
    def row(r,j):
        return mixed(d,r,j)/powers(d,r)
    a,b = Q(n+4,4),Q(n,4)
    assert row(2,1)-a*row(3,0)+b*t4 == 0
    t5 = (c3*s4+a*t4-row(3,1))/b
    m5 = c(5)*(384*powers(d,5)+160*powers(d,2)*powers(d,3))
    s5 = (mixed(d,5,0)-powers(d,5)*t5)/m5
    if n==3:
        s4h = s5
        t4h = (mixed(d,4,1)-s4h*fourth(d))/powers(d,4)
        assert t4h==197
    assert s4h == s5
    t6 = (a*t5-t4h)/b
    t7 = (row(3,2)-c3*s5-a*a*t5+2*a*b*t6)/b**2
    t8 = (c2*s5+a**3*t5-3*a*a*b*t6+3*a*b*b*t7-row(2,3))/b**3
    assert t8-3*t7+Q(13,4)*t6-Q(3,2)*t5+t4/4 == 0
    assert [t4,t5,t6,t7,t8] == [24-n+Q(4096,2**k) for k in range(4,9)]
    assert 32*(t4-t5)==4096 and 2*t5-t4==24-n
    assert (n==8) == (Q(n,16)+Q(1,2)==1)
    if n==24:
        assert s4==16*98280 and row(3,0)==872
        assert Q(48,2184)<Q(1,32)

# Sparse matrix units to check the mixed fourth traces by tensor products.
def edge(i,j):
    return {(i,j):1,(j,i):1}

def mul(a,b):
    out = {}
    for (i,j),x in a.items():
        for (u,k),y in b.items():
            if j==u:
                out[i,k] = out.get((i,k),0)+x*y
    return out

def jordan(a,b):
    ab,ba = mul(a,b),mul(b,a)
    return {z:ab.get(z,0)+ba.get(z,0) for z in ab.keys()|ba.keys()}

def tr(a):
    return sum(x for (i,j),x in a.items() if i==j)

def ip(a,b):
    return Q(tr(mul(a,b)),2)

def compare(word,n):
    ident = {(i,i):1 for i in range(n)}
    on_sym = 0
    for mask in range(16):
        left,right = ident,ident
        for k,h in enumerate(word):
            if (mask>>k)&1:
                left = mul(left,h)
            else:
                right = mul(right,h)
        on_sym += Q(tr(left)*tr(right)+tr(mul(left,right)),2)
    a,b,c,d = word
    all_b = 0
    for x,y,z,weight in [(b,c,d,166),(d,b,c,166),(c,b,d,-116)]:
        all_b += weight*ip(jordan(a,x),jordan(y,z))+52*ip(a,x)*ip(y,z)
    return all_b,on_sym,all_b-on_sym

A,B,C,D = edge(0,1),edge(2,3),edge(0,2),edge(1,3)
corner(3)
for n in range(4,25):
    corner(n)
    assert compare([A,A,B,B],n)==(52,4,48)
    assert compare([A,B,C,D],n)==(50,2,48)
print("PASS  22 corner sizes, fourth traces, moment reconstruction and multiplicities")

ranks = [full((1,),k) for k in range(1,5)]
assert ranks == [16407,3581,1458,Q(1531,2)]
S = [98280]+[t-2**k-23-4096*(Q(9,16)**k+23*Q(1,16)**k)
             for k,t in enumerate(ranks,1)]
assert S==[98280,8190,1890,675,315]
for k in range(1,5):
    assert S[k]==98280*Q(factorial(2*k),factorial(k)*prod(24+2*i for i in range(k)))
roots = [0,Q(1,8),Q(1,2),2]
counts = [46575,47104,4600,1]
for k in range(5):
    assert S[k]==sum(c*h**k for c,h in zip(counts,roots))
assert 105**2-4*15*182==105 and 10**2 < 105 < 11**2
print("PASS  spherical moments, angle counts and dual lattice obstruction")

X = 26*600+48+3*98280*8+98280*4600//2
assert X == 228418368 == 4620*(98579-98304//2)+196884//3
assert 300+98280+24*4096==196884
h4 = [(64*(r/2)-14)**2-76 for r in map(Q,roots)]
assert h4==[120,24,-72,2424]
line_sum = sum(c*x*sign for c,x,sign in zip(counts,h4,[1,-1,1,1]))/4
assert line_sum==1032432
norm = Q(4096,128)*(49+23)
first = 2*32*(Q(72,4)+2*49)
second = 32*(Q(9,16)*72+Q(16**2,4))
bound = Q((24-24+48+64)*4096,4*8**3)
assert (norm,first,second,bound)==(2304,7424,3344,224)
target = 900*norm-first-second-line_sum
assert target==4600*bound==1030400
flipped = (4600-2)*bound-2*bound
assert target-flipped==896
print("PASS  parity, signed triangle bound, and 896 deficit after one incorrect sign")

# Test the representation indices without the character expansion.
# Gelfand-Tsetlin interlacing of GL3, highest weight (a+b,b,0).
for a in range(13):
    for b in range(13):
        if a+b==0:
            continue
        d = a+2*b
        vals = [d-3*(d-i-j) for i in range(b,a+b+1) for j in range(b+1)
                for k in range(j,i+1)]
        assert len(vals)==(a+1)*(b+1)*(a+b+2)//2
        I2 = Q(powers(vals,2),6*len(vals))
        I3 = Q(powers(vals,3),-6*len(vals))
        assert I2==Q(a*a+a*b+b*b+3*a+3*b,12)
        assert I3==Q((a-b)*(2*a+b+3)*(a+2*b+3),60)
        assert I3/I2<=Q(2*d+3,5)
for a in (2,3):
    for t in (Q(0),Q(1,7),Q(1)):
        lower = Q(7-2*a,5)-t
        det = lower*(lower+(a-1)*(2-t))-a*(1-t)**2
        assert det==[Q(-11,25)+t/5,Q(-54,25)+6*t/5][a-2]
print("PASS  168 GL(3) examples by weight enumeration, two determinant polynomials")

# Check axes. A polynomial of degree at most six is determined at seven points.
for c in map(Q,[0,1,2,4,8,16,24,Q(1,2)]):
    t,a,u = c/12,2-c/6,c*(24-c)/48
    prim = [196883,0,Q(13858,3)*u,899*a*u,
            Q(644,3)*a*a*u+Q(2050,9)*u*u,Q(175,3)*a**3*u+Q(1075,9)*a*u**2]
    transverse=[sum(comb(i,k)*t**(i-k)*prim[k] for k in range(i+1))-(a+t)**i
                for i in range(6)]
    poly=[1]
    for root in [0,Q(1,16),Q(1,16),Q(1,2),Q(1,2)]:
        poly=[i-root*j for i,j in zip([0]+poly,poly+[0])]
    assert 1024*sum(i*j for i,j in zip(poly,transverse)) == (
        (2*c-1)*(17298+4053*c+6946*c*c-432*c**3+224*c**4))
    if c==Q(1,2):
        assert transverse==[96255*Q(0)**j+96256*Q(1,16)**j+4371*Q(1,2)**j
                            for j in range(6)]

def features(x,y):
    return [1,(x+y)/2,(x*x+y*y)/2,x*y]

s,b,r = Q(-1,24),Q(11,24),Q(1,48)
for v, masses in [(b,[(s,b,Q(78660,47)),(r,r,2944)]),
                  (r,[(s,r,Q(1636335,376)),(b,r,Q(2139,8))])]:
    T=[Q(13858,3),899*v,(496*a*v+148*v*v)/3+965*u/9,992*v*v/3-116*a*v+40*u/3]
    masses.append((a,v,2*v*v/u))
    assert T==[sum(m*features(x,y)[i] for x,y,m in masses) for i in range(4)]
print("PASS  charge bound, equality multiplicities and squared block norms")

# Weighted two-coordinate obstruction. These are derivatives, not integer blocks.
types=[(Q(1),Q(1),Q(1),Q(-1,5)),(Q(5,8),Q(1,2),Q(-56,5),Q(8,5))]
def movement(i,j):
    return sum(i*h**(i-1)*dh*t**j+j*t**(j-1)*dt*h**i for h,t,dh,dt in types)
assert [movement(i,4) for i in range(2)]==[0,0]
change = [4*movement(i+2,2) for i in range(2)]
assert change == [Q(-51,10),Q(-93,80)]
u = change[1]/change[0]
r2 = Q(9,10)*u**2
new = -change[0]/r2
assert u==Q(31,136) and new==Q(314432,2883)
dm = [-(2*movement(i+2,0)-4*movement(i,2)+new*u**i) for i in range(4)]
test = [dm[i+2]-dm[i+1]/4+dm[i]/64 for i in range(2)]
assert test == [Q(970247,230640),Q(13807,3720)]
assert test[1]/test[0]==Q(856034,970247)
print("PASS  first variations in the two-coordinate weighted model")
