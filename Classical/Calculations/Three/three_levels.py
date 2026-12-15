# SPDX-License-Identifier: Apache-2.0
"""Check the three-interior spectrum theorem. Run with Python >=3.9 and SymPy."""
from math import isqrt
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

c, k, h, z = sp.symbols("c k h z")
R = sp.Rational
t = c/12
a = 2-2*t
n = c*(24-c)/48

# Moments at interior levels only, in increasing order starting at zero.
s = [196883-k,
     16407*c-2,
     1271*c**2+2310*c-4,
     93*c**3+465*c**2+900*c-8,
     (13*c**4+120*c**3+534*c**2+864*c)/2-16,
     (7*c**5+100*c**4+740*c**3+2720*c**2+3840*c)/16-32]
H = sp.Matrix(3, 3, lambda i, j: s[i+j])
D = sp.factor(H.det())
q = [sp.factor(-x) for x in H.adjugate()*sp.Matrix(s[3:])]
# Two applications of the monic recurrence, keeping D and D^2 as scale.
u6 = -sum(q[i]*s[i+3] for i in range(3))
u7 = -D*(q[0]*s[4]+q[1]*s[5])-q[2]*u6
tr7 = -637*n**3*a/54-2513*n**2*a**3/36-301*n*a**5/12
G = sp.Poly((h-t)**7-7*a*(h-t)**6/4, h)
E = (u7+G.nth(6)*D*u6
     +D**2*(sum(s[i]*G.nth(i) for i in range(6))
             +(k-1)*G.nth(0)-3*a**7/4-tr7))

A = 5*c**4+80*c**3+280*c**2+88*c+96
B = 6*(c-24)*(150*c**3-6127*c**2+41314*c+131256)
J = c**3*(c-24)**3*(2*c-1)*(5*c-142)*(5*c+22)**3*(7*c+68)
x = 24-c
L = 2*(x*x-55*x+748)*(k-1)-(2*x-1)*(5*x+22)*(7*x+68)
assert sp.expand(6144*E-J*L*(A*k+B)) == 0
assert L.subs({c:R(1,2), k:96256}) == 0
print("Seventh relation and the endpoint factor verified.")

# Monic cubic after imposing the non-endpoint factor.
K = -B/A
P = (h**3-(c+6)*h**2/6
     +((261*c**3+2968*c**2+5788*c+720)*h-A)/(48*(578*c-7)))
assert sp.cancel((D*h**3+sum(q[i]*h**i for i in range(3))-D*P).subs(k,K)) == 0
# Trace of h^i on Q(c)[h]/(P) gives the unweighted moments.
coeff = sp.Poly(P,h)
T = sp.Matrix([[0,0,-coeff.nth(0)], [1,0,-coeff.nth(1)], [0,1,-coeff.nth(2)]])
moments = [sp.trace(T**i) for i in range(5)]
V = sp.Matrix(3, 3, lambda i,j: moments[i+j])
disc = sp.factor(sp.discriminant(P,h))
assert sp.cancel(V.det()-disc) == 0
product = sp.factor(D.subs(k,K)/disc)
pairs = sp.factor(sp.cancel(sp.trace(H.adjugate().subs(k,K)*V)/disc))

def difference(f):
    """Cleared divided difference of the rational function f."""
    r, d = sp.fraction(sp.cancel(f))
    return sp.exquo(r*d.subs(c,z)-d*r.subs(c,z), c-z, c,z)

F = difference(K)
U = sp.resultant(F, difference(product), z)
W = sp.resultant(F, difference(pairs), z)
divisor = sp.Poly(sp.gcd(U,W), c).monic()
assert divisor == sp.Poly((181*c**2-4344*c-11092)*A**3,c).monic()
print("GCD of divided-difference resultants up to scale:", sp.factor(divisor.as_expr()))

# Projective rational root sieve. Infinity contributes -180 modulo p.
remaining = list(range(1,96257))
evalA = sp.lambdify(c,A,modules="math")
evalB = sp.lambdify(c,B,modules="math")
for p in range(67,410):
    if any(p % t == 0 for t in range(2,isqrt(p)+1)):
        continue
    good = {-180 % p}
    for x in range(p):
        d,b = evalA(x)%p, evalB(x)%p
        assert d or b
        if d:
            good.add((-b*pow(d,-1,p)) % p)
    remaining = [m for m in remaining if m%p in good]
print("Sieve survivors:", remaining)
assert remaining == [1,987,7449,11911,40496,57478,57750,63366,83056,96256]

candidates = {}
for m in remaining:
    for r in sp.ground_roots(m*A+B,c):
        if R(1,2) < r < R(47,2):
            candidates[r] = (m,product.subs(c,r))
print("Candidates c -> (k, product):", candidates)
assert candidates == {
    R(4,5):(57478,1753944630048),
    2:(11911,R(39843897318002815488,2346325)),
    R(26,5):(987,R(12392424498519936,121)),
    12:(1,R(3537873642042996048,15625))}
assert [r for r,(_,w) in candidates.items() if w.is_integer] == [R(4,5)]

# Positive control with exact moments and direct check of the seventh identity.
data = {c:R(4,5),k:57478}
levels = [R(1,15), R(2,5), R(2,3)]
assert sp.cancel(P.subs(data)-sp.prod(h-r for r in levels)) == 0
masses = sp.Matrix(3,3,lambda i,j: levels[j]**i).inv()*sp.Matrix(s[:3]).subs(data)
assert list(masses) == [129168,8671,1566]
assert all(sum(w*r**i for r,w in zip(levels,masses)) == si.subs(data)
           for i,si in enumerate(s))
assert sp.prod(masses) == product.subs(data)
assert sum(masses[i]*masses[j] for i in range(3) for j in range(i)) == pairs.subs(data)
assert (sum(w*G.eval(r) for r,w in zip(levels,masses))
        +(k-1)*G.eval(0)-3*a**7/4-tr7).subs(data) == 0
print("Potts spectrum passes all scalar checks:", list(zip(levels,masses)))
