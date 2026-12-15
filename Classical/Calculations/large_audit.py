# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic certificates for LargeAudit.md. Standard library only."""
from fractions import Fraction as Q
from math import comb, prod


def G(c):
    return 1 + Q((2*c-1)*(5*c+22)*(7*c+68), 2*(c*c-55*c+748))


def traces(c):
    """Full moments from the primary trace identities in TwoEnergies."""
    t, a, n = c/12, 2-c/6, c*(24-c)/48
    m = [196883, 0, 13858*n/3, 899*a*n,
         644*a*a*n/3+2050*n*n/9, 175*a**3*n/3+1075*a*n*n/9]
    return [sum(comb(i,j)*t**(i-j)*m[j] for j in range(i+1))
            - (a+t)**i + 2**i + int(i==0) for i in range(6)]


def data(b):
    """Rows 0, 1/16, 1/2 for the Ising component, both stress lines deleted."""
    a = Q(1,2)
    z = [96255,8192*b-2,1203*b+646*b*b-4,479*b+246*b*b+48*b**3-8]
    y = [96256,7936*b,1088*b+608*b*b,416*b+216*b*b+44*b**3]
    x = [4371,279*b,19*b+17*b*b,5*b+3*b*b+b**3]
    w = 224*b+137*b*b+30*b**3+3*b**4-16
    r = [v-2**k-int(k==0) for k,v in enumerate(traces(b))]
    # Recover y,z and w independently from the sum stress and x.
    assert all(r[k]==x[k]+y[k]+z[k] for k in range(4))
    for k in range(1,5):
        d = (traces(a+b)[k+1]-traces(a)[k+1]-traces(b)[k+1])
        for i in range(1,k):
            j = k+1-i
            d -= comb(k+1,i)*(x[i]/Q(2**j)+y[i]/Q(16**j))
        assert 16*d/(k+1) == (8*x[k]+y[k] if k<4 else r[4]-w)
    return z,y,x,w,r


def poly(roots):
    """Coefficients in increasing powers, with factors r minus t."""
    p = [Q(1)]
    for r in roots:
        p = [r*x-y for x,y in zip(p+[0],[0]+p)]
    return p


def dot(p,v):
    return sum(a*b for a,b in zip(p,v))


def evaluate(p,t):
    return sum(a*t**i for i,a in enumerate(p))


def check(m):
    b = 1-Q(6,m*(m+1))
    z,y,x,w,r = data(b)
    K = sorted({Q(((m+1)*i-m*j)**2-1,4*m*(m+1))
                for i in range(1,m) for j in range(1,m+1)})
    Z,Y,X = [[h for h in K if h+e<=2] for e in [0,Q(1,16),Q(1,2)]]
    l,L = X[-2:]
    # Upper bound on the X fourth moment, using an integral count at L.
    caps = []
    for a,d in zip(X[1:-2],X[2:-1]):
        g = [0,a*d,-a-d,1]
        assert all(evaluate(g,t)>=0 for t in X)
        M = dot(g,x)
        top = evaluate(g,L)
        caps.append((l*M+(a+d)*x[3]-a*d*x[2]+(L-l)*top*(M//top),a,d))
    cap,aa,dd = min(caps)
    best = None
    for a,d in zip(Z[1:],Z[2:]):
        for c,f in zip(Z[1:],Z[2:]):
            if c<d:
                continue
            p = poly([a,d,c,f])
            bound = dot(p,z+[w+7*cap])/p[0]
            if best is None or bound<best[0]:
                best = (bound,a,d,c,f)
    if m not in (7,11):
        polynomial = poly(best[1:])
        assert polynomial[0]>0 and all(evaluate(polynomial,t)>=0 for t in Z)
        return best[0]

    def joint(roots,excluded):
        p,q,v = map(poly,roots)
        assert p[0]>0 and p[5]==q[5]==v[5]==-1
        assert v[4]==8*q[4]-7*p[4]
        for row,H in [(p,Z),(q,Y),(v,[u for u in X if u not in excluded])]:
            assert all(evaluate(row,t)>=0 for t in H)
        # x4 drops out. Each member of excluded occurs once.
        A = dot(p,z)+dot(q,y)+dot(v,x)+p[4]*w+q[4]*(r[4]-w)-r[5]
        return (A-sum(evaluate(v,u) for u in excluded))/p[0]

    if m==7:
        assert l==Q(9,7) and L==Q(323,224)
        a,d = Q(3,28),Q(5,32)
        g = [0,a*d,-a-d,1]
        assert all(evaluate(g,t)>=0 for t in X)
        assert dot(g,x)<evaluate(g,L)+evaluate(g,l)<2*evaluate(g,L)
        A = [Q(i,224) for i in (15,24,120,143,399)]
        B = [Q(i,224) for i in (8,15,99,120,399)]
        # L absent. Nonnegativity is only required on X minus L.
        X.remove(L)
        u = joint([A,B,[0,a,d,l,Q(-9,16)]],[])
        X.append(L)
        # L occurs once and l is absent.
        X.remove(l)
        v = joint([A,B,[0,Q(3,224),a,Q(3,4),Q(13,112)]],[L])
        assert (u,v)==(Q(34182134719,855855),Q(34165077754,855855))
        return max(u,v)
    A = [Q(i,528) for i in (48,63,288,323,1023)]
    B = [Q(i,528) for i in (24,35,224,255,1105)]
    C = [Q(i,528) for i in (0,3,63,80,783)]
    return joint([A,B,C],[])


if __name__=='__main__':
    for c in [Q(1),Q(6,5),Q(227,10),Q(223,10),Q(221,10),Q(45,2)+Q(6,41*42)]:
        print("G",c,G(c),float(G(c)))
    assert G(Q(45,2)+Q(6,41*42))<39940
    assert G(Q(223,10))+2433<39940
    for m in range(5,41):
        v=check(m)
        print("index",m,v,float(v))
        assert v<39940
