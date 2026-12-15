# Three transverse eigenvalues characterize an axis

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Pass, with two steps to include in the proof.** The numerical conclusion of [quad3.py](quad3.py) holds. One must exclude singular moment matrices and check the common factor in the last two polynomials. The script prints data for both steps. I verified them separately and repeated the integer search using different primes, unscaled moments and no resultants.

Let $x$ be stationary on the unit sphere in $P=\omega^\perp$ with $F_x x=mx$, choosing its sign so $m\ge0$. If $F_x$ on $P\cap x^\perp$ has at most three distinct eigenvalues, then

$$
m=46/\sqrt{141},\qquad e=\frac{\omega}{48}+\frac{\sqrt{141}}{24}x
$$

is the axis formula. In particular $x$ is the **unit normalization** of $e-\omega/48$. No maximality assumption is needed. This characterizes such stationary directions and leaves their existence open.

## 1. Singular cases

Write $n=196882$, $s=m^2$. The unscaled transverse moments from [Forced §1](../OneDirection/Forced.md) are
$$
T=\left(n,-m,13858/3-s,m(899-s),2050/9+644s/3-s^2,
m(1075/9+175s/3-s^2)\right).
$$
Substitution into the mixed laws checks the coefficients. For the fifth trace the two coefficients are $5(89/3+4-22)$ and $5(185/9+10/3)$. Removal of the stationary line subtracts exactly one copy of $m^j$, even when another eigenvector has the same eigenvalue.

Let $H=(T_{i+j})_{i,j=0}^2$, $b=(T_3,T_4,T_5)^t$. Direct expansion gives
$$
\det H=\frac{92}3(2343s+6724)(526604-8319s),\qquad
(\operatorname{adj}H\, b)_2=-36m(2343s+6724)(8319s-202964)
$$
where the index 2 is the last component. For support at most three, $H$ and $[H\mid b]$ have rank equal to the support size by Vandermonde factorization with positive masses. At the only possible singularity $s=526604/8319$ the displayed replacement minor is nonzero. This rules out support one or two using only the moments.

At $m=0$ the invertible matrix forces the monic nodal cubic $t^3-(T_4/T_2)t$ by the three moment recurrence equations. The nonzero nodes have equal multiplicity $T_2^2/(2T_4)=1171001/25$, impossible. Thus the rescaling in the script loses no solutions.

## 2. Audit of the elimination

For $m>0$ the moments of $z=m\lambda$ are $M_j=m^jT_j$. For a nodal cubic $P(z)=az^3+b_1z^2+cz+d$ with three simple roots, multiply the Lagrange indicator of a node $z$ by its derivative denominator and sum against the measure. Its mass $w_z$ satisfies
$$
w_z P'(z)=aM_2+(b_1+az)M_1+(c+b_1 z+az^2)M_0.
$$
The resultant in $z$ is a nonzero scalar times $\prod_z(w-w_z)$ at any admissible parameter, since $a\ne0$ and every $P'(z)\ne0$. This holds with repeated **masses**, and also when a node is zero. The content removed in forming the script's $F$ is $207s^3(2343s+6724)^5(8319s-526604)$, nonzero here. Writing $F=Lw^3-nLw^2+Uw+V$, we obtain $U-pL=V+qL=0$, with $p,q$ the second and third elementary symmetric functions of the masses. There is no assumption that $s$ is rational or that it reduces to a prime field.

The second primitive resultant is integral, has 36 terms and total degree seven. Sorting residue triples and then restoring all permutations covers every ordered pair including ties and zero residues. The product $449\cdot457=205193>n$ uniquely lifts each of the first two positive masses. The sum fixes the third. I reproduced 495 and 462 residue pairs, 17,494 ordered-by-size candidates, and one exact survivor
$$
(4371,96255,96256),\qquad p=10106586861,\qquad q=40497845114880.
$$
For these values the polynomial gcd of $U-pL$ and $V+qL$ is $141s-2116$ up to a nonzero constant. This last gcd excludes other roots of the individual degree-seven equations. The resultant alone would not do so.

The unscaled eigenvalues are $11/\sqrt{141},-1/\sqrt{141},1/(2\sqrt{141})$, respectively, by the cubic and the first three moments. From $x^2=\omega/6+mx$ we obtain $e^2=2e$ and $\|e\|^2=1/4$. The transverse eigenvalues of $L_e$ are $1/2,0,1/16$. The two other lines are $e,\omega-e$ with energies $2,0$. The sign and axis conclusion uses [Foundations §3](../Reconstruction/Foundations.md) under the full mixed laws. Here “axis” refers to the real weight-two algebra. No ambient vertex algebra is presumed.

## 3. Independent certificate

There is a shorter elimination avoiding both resultants and allowing $m=0$ throughout. The unscaled nodal cubic $At^3+Bt^2+Ct+D$ has coefficients
$$
\begin{aligned}
A&=69(526604-8319s), & B&=81m(8319s-202964),\\
C&=-99828s^2+1538913s-1791700, &D&=-40m(327s-5495).
\end{aligned}
$$
Check $AT_{j+3}+BT_{j+2}+CT_{j+1}+DT_j=0$ for $j=0,1,2$. Let $R$ be the Vandermonde matrix with columns $(1,\lambda,\lambda^2)^t$, $W$ the diagonal matrix of masses, and $\Delta=A^4\det(R)^2$ the cubic discriminant. Then $H=RWR^t$, so
$$
q\Delta=A^4\det H,\qquad
p\Delta=A^4\operatorname{tr}((\operatorname{adj}H)RR^t).
$$
Indeed $p/q=\operatorname{tr}(W^{-1})$. The entries of $RR^t$ are ordinary unweighted power sums, obtained by Newton's identities. The three expressions $\Delta$ and the two right sides are even polynomials in $m$ of degree at most 14 by expansion. Dividing by three gives exactly the script's $L,U,-V$.

For each prime keep pairs where the two equations in $s$ have a common polynomial factor modulo the prime, **or** both leading coefficients vanish. The latter case retains a possible common root at infinity. This is necessary because a primitive integer factor common over the rationals can reduce to a constant. The gcd test accepts irreducible factors of all degrees. For the final triple the reduced gcd at 461 has degree one with both leading coefficients nonzero, so a rational common divisor has degree at most one. Direct substitution proves the common root.

The following self-contained check uses Python 3.9 or later and the standard library. Polynomial coefficients are in ascending order. The interpolation uses the eight distinct squares from $0^2$ through $7^2$.

```python
from fractions import Fraction as Q
from itertools import permutations, product

n = 196882

def data(m):
    s = m*m
    a,b,c,d,e,f = (n, -m, Q(13858,3)-s, (899-s)*m,
                   Q(644,3)*s+Q(2050,9)-s*s, (Q(175,3)*s+Q(1075,9)-s*s)*m)
    A,B = 69*(526604-8319*s), 81*m*(8319*s-202964)
    C,D = -99828*s*s+1538913*s-1791700, -40*m*(327*s-5495)
    t = (a,b,c,d,e,f)
    assert all(A*t[j+3]+B*t[j+2]+C*t[j+1]+D*t[j]==0 for j in range(3))
    det = a*c*e+2*b*c*d-a*d*d-e*b*b-c**3
    assert det == Q(92,3)*(2343*s+6724)*(526604-8319*s)
    assert a*c*f+b*d*d+b*c*e-c*c*d-b*b*f-a*d*e == -Q(4,9)*(2343*s+6724)*B
    disc = B*B*C*C-4*A*C**3-4*B**3*D-27*A*A*D*D+18*A*B*C*D
    J = (c*e-d*d, 2*(c*d-b*e), 2*b*d+a*e-3*c*c, 2*(b*c-a*d), a*c-b*b)
    N = (3, -B, B*B-2*A*C, -B**3+3*A*B*C-3*A*A*D,
         B**4-4*A*B*B*C+2*A*A*C*C+4*A*A*B*D)
    tr = sum(J[k]*N[k]*A**(4-k) for k in range(5))
    return [Q(x,3) for x in (disc,tr,det*A**4)]

def interpolate(k):
    c = [Q(0)]*8
    for i in range(8):
        v = [data(i)[k]]
        for j in range(8):
            if i != j:
                v = [(x-j*j*y)/(i*i-j*j) for x,y in zip([0]+v,v+[0])]
        c = [x+y for x,y in zip(c,v)]
    assert all(x.denominator==1 for x in c)
    return list(map(int,c))

L,U,W = map(interpolate,range(3))
def value(P,s):
    return sum(x*s**i for i,x in enumerate(P))
for m in range(-15,16):
    assert data(m) == [value(P,m*m) for P in (L,U,W)]

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def gcdmod(f,g,r):
    f,g = trim(f),trim(g)
    while g:
        h = pow(g[-1],-1,r)
        while len(f)>=len(g):
            a = f[-1]*h%r
            for i,b in enumerate(g):
                j = len(f)-len(g)+i
                f[j] = (f[j]-a*b)%r
            trim(f)
        f,g = g,f
    return f

def equations(x,y,z,r):
    p,q = x*y+x*z+y*z,x*y*z
    return [[(k*a-b)%r for a,b in zip(L,P)] for k,P in ((p,U),(q,W))]

def keep(x,y,z,r):
    f,g = equations(x,y,z,r)
    return (f[-1]==g[-1]==0) or len(gcdmod(f,g,r))!=1

def residues(r):
    pairs = set()
    for x in range(r):
        for y in range(x,r):
            z = (n-x-y)%r
            if y<=z and keep(x,y,z,r):
                pairs.update((a,b) for a,b,c in permutations((x,y,z)))
    return pairs

a,b = 461,467
A,B = residues(a),residues(b)
assert (len(A),len(B)) == (456,495)
def crt(x,y):
    return x+a*((y-x)*pow(a,-1,b)%b)

triples = []
for (h,i),(j,k) in product(A,B):
    x,y = crt(h,j),crt(i,k)
    z = n-x-y
    if 1<=x<=y<=z:
        triples.append((x,y,z))
assert len(triples)==15717
for r,count in ((463,33),(479,1)):
    triples = [t for t in triples if keep(*t,r)]
    assert len(triples)==count
assert triples == [(4371,96255,96256)]
x,y,z = triples[0]
f,g = equations(x,y,z,461)
assert f[-1] and g[-1] and len(gcdmod(f,g,461))==2
s = Q(2116,141)
assert value(L,s) != 0
assert value(U,s) == (x*y+x*z+y*z)*value(L,s)
assert value(W,s) == x*y*z*value(L,s)
print(triples,s)
```
