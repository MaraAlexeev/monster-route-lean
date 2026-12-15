# SPDX-License-Identifier: Apache-2.0
"""Exact certificate for ThreeReproof.md. Run with Python 3 and SymPy."""
from itertools import combinations_with_replacement
import sympy as s

m, x, w, t, E, F = s.symbols('m x w t E F')
N = 196882
r = s.Rational
S = [N, -m, r(13858,3) - m**2, 899*m - m**3,
     r(644,3)*m**2 + r(2050,9) - m**4,
     r(175,3)*m**3 + r(1075,9)*m - m**5]

H = s.Matrix(3, 3, lambda i,j: S[i+j])
assert s.expand(H.det() - r(92,3)*(2343*m**2 + 6724)*(526604 - 8319*m**2)) == 0
c, b, a = map(s.factor, -H.inv()*s.Matrix(S[3:]))
P = x**3 + a*x**2 + b*x + c
Q = N*(x**2 + a*x + b) + S[1]*(x + a) + S[2]
B = s.cancel(-7555707*(8319*m**2 - 526604)**4 *
             s.resultant(P, w*s.diff(P,x) - Q, x))
B = s.Poly(B.subs(m**2,t), w, domain=s.ZZ[t])
D, second, U, negV = B.all_coeffs()
V = -negV
assert s.expand(second + N*D) == 0
assert [s.degree(h,t) for h in (D,U,V)] == [7,7,6]
R = s.Poly(s.resultant(U-E*D, V-F*D, t), E,F, domain=s.ZZ)
assert R.total_degree() == 7
terms = [(i,j,int(c)) for (i,j),c in R.terms()]

def invariants(a,b,c):
    return a*b + a*c + b*c, a*b*c

C = list(range(1,N-1))
print('modulus  residue-count  integer-count')
for p in s.primerange(61,138):
    monomials = [(i,j,c%p) for i,j,c in terms]
    residues = set()
    for a in range(p):
        for b in range(a,p):
            c = (N-a-b)%p
            if c < b:  # Only the sorted residue triples are needed.
                continue
            u,v = invariants(a,b,c)
            if sum(z*(u%p)**i*(v%p)**j for i,j,z in monomials) % p == 0:
                residues.update((a,b,c))
    C = [n for n in C if n%p in residues]
    print(p, len(residues), len(C))

assert C == [4371,63365,96255,96256]
triples = [L for L in combinations_with_replacement(C,3) if sum(L) == N]
assert triples == [(4371,96255,96256)]
u,v = invariants(*triples[0])
G = s.gcd(s.Poly(U-u*D,t), s.Poly(V-v*D,t))
assert G.primitive()[1].as_expr() == 141*t - 2116
print('candidates', C, 'triple', triples[0], 'E,F', (u,v), 'gcd', G.as_expr())

# Check existence at the endpoint directly without using the resultants.
d = s.sqrt(141)
atoms = [(96255,-1/d),(96256,1/(2*d)),(4371,11/d)]
for i, si in enumerate(S):
    assert s.simplify(sum(n*z**i for n,z in atoms) - s.sympify(si).subs(m,46/d)) == 0
print('All six endpoint moments verified.')
