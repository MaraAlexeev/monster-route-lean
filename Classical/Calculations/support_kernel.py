# SPDX-License-Identifier: Apache-2.0
"""Independent rational checks for SupportAndKernelAudit.md. Standard library only."""
from fractions import Fraction as Q
from math import comb, prod

# Entries name the absolute Kac numerators k in each row Z, Y, X.
# They determine a linear combination by interpolation. We check every label.
KNOTS = {
    5: ([1, 3, 4, 7, 8, 9, 14], [2, 3, 7, 8], [1, 2, 4, 7, 13]),
    6: ([1, 3, 4, 8, 10, 11], [2, 3, 5, 8, 10], [2, 3, 5, 8, 15]),
    7: ([1, 4, 5, 9, 12, 20], [3, 4, 9, 10, 11, 20], [2, 3, 6, 18]),
    8: ([1, 5, 6, 10, 13, 14], [3, 4, 7, 10, 12, 23], [2, 3, 7, 20]),
    9: ([1, 6, 7, 11, 15], [4, 5, 8, 13, 14, 26], [3, 4, 7, 8, 23]),
    10: ([1, 6, 7, 16, 17], [4, 5, 9, 12, 15, 29], [3, 4, 9, 12, 25]),
    11: ([1, 7, 8, 17, 18], [5, 6, 13, 15, 16, 32], [3, 4, 8, 9, 28]),
    12: ([1, 8, 9, 19, 20, 35], [5, 6, 11, 14, 17, 18], [4, 5, 10, 30]),
    13: ([1, 9, 10, 21, 22, 38], [6, 7, 9, 10, 18, 19], [2, 3, 9, 10, 33]),
    14: ([1, 9, 10, 22, 23, 41], [6, 7, 13, 20, 21], [3, 4, 10, 11, 35]),
    15: ([1, 10, 11, 23, 24], [6, 7, 14, 17, 22, 43], [5, 6, 13, 14, 37]),
    16: ([1, 10, 11, 18, 25, 26, 46], [7, 8, 15, 18, 23], [3, 4, 12, 40]),
    17: ([1, 11, 12, 19, 27, 49], [7, 8, 16, 19, 25], [5, 6, 13, 14, 42]),
    18: ([1, 12, 13, 28, 29, 52], [8, 9, 20, 25, 26], [4, 5, 13, 14, 45]),
    19: ([1, 13, 14, 30, 31, 55], [8, 9, 18, 27, 28], [5, 6, 14, 15, 47]),
    20: ([1, 13, 14, 32, 33], [9, 10, 19, 28, 29, 57], [6, 7, 15, 16, 50]),
    21: ([1, 14, 15, 23, 33, 34, 60], [9, 10, 20, 30, 31], [5, 6, 16, 52]),
    22: ([1, 15, 16, 35, 36, 63], [10, 11, 21, 31, 32], [4, 5, 16, 17, 55]),
    23: ([1, 15, 16, 36, 37, 66], [10, 11, 22, 25, 33], [6, 7, 17, 18, 57]),
    24: ([1, 16, 17, 38, 39, 69], [11, 12, 26, 33, 34], [3, 4, 17, 18, 60]),
    25: ([1, 17, 18, 39, 40, 72], [11, 12, 24, 35, 36], [5, 6, 18, 19, 62]),
    26: ([1, 17, 18, 28, 41, 74], [11, 12, 28, 37, 38], [7, 8, 20, 21, 64]),
    27: ([1, 18, 19, 29, 42, 43, 77], [12, 13, 29, 38, 39], [6, 19, 20, 67]),
    28: ([1, 19, 20, 44, 45, 80], [12, 13, 27, 30, 40, 79], [9, 10, 23, 69]),
    29: ([1, 20, 21, 46, 47, 83], [13, 14, 31, 40, 41], [5, 6, 21, 22, 72]),
    30: ([1, 20, 21, 47, 48, 86], [13, 14, 29, 42, 43], [7, 8, 22, 23, 74]),
    31: ([1, 21, 22, 49, 50, 89], [14, 15, 30, 33, 43], [3, 4, 21, 22, 77]),
    32: ([1, 21, 22, 50, 51], [14, 15, 34, 45, 46, 90], [10, 11, 26, 27, 79]),
    33: ([1, 22, 23, 52, 53, 94], [15, 16, 35, 45, 46, 93], [9, 25, 26, 82]),
    34: ([1, 23, 24, 53, 54], [15, 16, 36, 47, 48, 96], [10, 11, 26, 27, 84]),
    35: ([1, 23, 24, 55, 56, 100], [16, 17, 34, 49, 50], [8, 9, 26, 27, 86]),
    36: ([1, 24, 25, 57, 58, 103], [16, 17, 35, 50, 51], [6, 7, 25, 26, 89]),
    37: ([1, 25, 26, 58, 59, 106], [17, 18, 36, 39, 52], [7, 8, 27, 28, 91]),
    38: ([1, 26, 27, 60, 61], [17, 18, 40, 52, 53, 107], [11, 12, 29, 30, 94]),
}
E = (Q(0), Q(1, 16), Q(1, 2))


def G(c):
    return 1 + (2*c-1)*(5*c+22)*(7*c+68)/(2*(c*c-55*c+748))


def full(c):
    """Full single-stress traces in the normalization of TwoEnergies."""
    t, a, n = c/12, 2-c/6, c*(24-c)/48
    M = (196883, 0, 13858*n/3, 899*a*n, 644*a*a*n/3+2050*n*n/9,
         175*a**3*n/3+1075*a*n*n/9)
    return [sum(comb(j,i)*t**(j-i)*M[i] for i in range(j+1))
            -(a+t)**j+2**j+int(j == 0) for j in range(6)]


def totals(b):
    """Derive the row data directly from shifted contractions and stress traces."""
    t = 2*b/47
    n = b/2 - Q(47,4)*t*t
    # q' = q-t f, f=omega-e, on X. q'^2=2(1-2t)q+2t^2 f.
    A = (4371, 0, 38*n, 10*(1-2*t)*n)
    X = [sum(comb(j,i)*(3*t/2)**(j-i)*A[i] for i in range(j+1))
         for j in range(4)]
    assert X == [4371,279*b,19*b+17*b*b,5*b+3*b*b+b**3]
    U, V, W = [full(c) for c in (b, Q(1,2), b+Q(1,2))]
    R = [u - 2**j - int(j == 0) for j,u in enumerate(U)]
    Y = [96256]
    for j in range(1,5):
        d = W[j+1] - U[j+1] - V[j+1]
        for i in range(1,j):
            d -= comb(j+1,i)*sum(e**(j+1-i)*v[i] for e,v in zip(E[1:],(Y,X)))
        combined = 16*d/(j+1)
        if j<4:
            Y.append(combined-8*X[j])
    Z = [R[i]-Y[i]-X[i] for i in range(4)]
    w = R[4]-combined
    assert Z == [96255,8192*b-2,1203*b+646*b*b-4,479*b+246*b*b+48*b**3-8]
    assert Y == [96256,7936*b,1088*b+608*b*b,416*b+216*b*b+44*b**3]
    assert w == 224*b+137*b*b+30*b**3+3*b**4-16
    return Z + Y + X + [R[4],R[5],w]


def seventh(b,j):
    """Apply the scalar identity in Seventh (2) to q+j*e, deleting e and q."""
    c = b+Q(j,2)
    a, t, n = 2-c/6, c/12, c*(24-c)/48
    def p(z):
        return (z-t)**6*(z-t-7*a/4)
    primary = -637*n**3*a/54 - 2513*n*n*a**3/36 - 301*n*a**5/12
    return (lambda e,h:p(h+j*e)), primary-p(a+t)+p(0)-p(2*j)


def solve(A, rhs):
    """Row reduction with exact rationals and no column exchanges."""
    n = len(rhs)
    assert len(A)==n and all(len(row)==n for row in A)
    B = [list(map(Q, row+[v])) for row,v in zip(A,rhs)]
    for i in range(n):
        k = next(k for k in range(i,n) if B[k][i])
        B[k],B[i] = B[i],B[k]
        B[i] = [a/B[i][i] for a in B[i]]
        for j,row in enumerate(B):
            if i!=j and row[i]:
                B[j] = [a-row[i]*b for a,b in zip(row,B[i])]
    return [row[-1] for row in B]


def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))


def certify(m):
    d = m*(m+1)
    b = 1-Q(6,d)
    extra = [seventh(b,j) for j in ((0,1) if m==13 else (1,))]
    known = totals(b)+[v for p,v in extra]
    def features(row,k):
        h = Q(k*k-1,4*d)
        f = [int(i==row)*h**j for i in range(3) for j in range(4)]
        f += [h**4,h**5,(1,0,-7)[row]*h**4]
        return f+[p(E[row],h) for p,v in extra]
    nodes = [(i,k) for i,ks in enumerate(KNOTS[m]) for k in ks]
    coeff = solve([features(i,k) for i,k in nodes],
                  [int((i,k)==(0,1)) for i,k in nodes])
    K = {abs((m+1)*i-m*j) for i in range(1,m) for j in range(1,m+1)}
    allowed = {(i,k) for i,e in enumerate(E) for k in K if e+Q(k*k-1,4*d)<=2}
    assert set(nodes)<=allowed
    for i,k in allowed:
        assert dot(coeff,features(i,k)) >= int((i,k)==(0,1))
    value = dot(coeff,known)
    assert value<38869
    return value


def tail(d):
    A = (196904953440,141204148699,169328851086,34868223270,6077889675,215601750)
    return sum(c*d**i for i,c in enumerate(A))/5080320


def quintics(b):
    """The continuous upper bound. Each row polynomial is nonnegative on its interval."""
    p = [Q(2)] + [Q(7,60),Q(8,13)]*2
    q = [Q(31,16)] + [Q(1,18),Q(11,24)]*2
    r = [Q(3,2), Q(0), -Q(1322,585)] + [Q(7,60)]*2
    assert sum(r) == 8*sum(q)-7*sum(p)
    def poly(roots):
        a = [Q(1)]
        for v in roots:
            a = [v*x-y for x,y in zip(a+[0],[0]+a)]
        return a
    P,Qy,R = map(poly,(p,q,r))
    coeff = P[:4]+Qy[:4]+R[:4]+[Qy[4],-1,P[4]-Qy[4]]
    return dot(coeff,totals(b))/prod(p)


def support_signs():
    # The two cleared identities each have degree at most six.
    for i in range(7):
        b = Q(i,100)
        Z = (3-8*b)*(1-b)
        k = (7+30*b)/16
        N4 = 7*(13+12*b)/((3-8*b)**2*(3+4*b))
        for A,fac in (
            ((9+186*b)/8,-25*(2*b+1)**3*(11895240*b**3+2444866*b*b-518227*b+19221)/512),
            (2+25*b,81*(2*b+1)**3*(1+255*b-2664*b*b-8932*b**3))):
            u = A/Z
            N = u*u + u*(u+1)*(3-(4*b+2*k)*u)/(2*k+b-6*b*k*u)
            assert (N-N4)*Z**3*(3+4*b)*8*(2*k+b-6*b*k*u)==fac
    end = Q(3,68)
    assert 2444866*end**2-518227*end+19221>0 and 2*2444866*end<518227
    assert 2664*end+8932*end**2<255


if __name__=='__main__':
    support_signs()
    assert G(Q(17,20))<2 and G(Q(449,20))<38869 and 2433+G(Q(223,10))<38869
    for i in range(6):  # Both sides are polynomials in b of degree at most five.
        b = Q(i,5)
        assert quintics(b)==tail(1-b)
    assert 141204148699-Q(2*169328851086,20)-Q(4*6077889675,8000)>0
    assert tail(Q(1,26))<39940
    assert tail(Q(1,260))<38869
    print("Support signs and continuous certificates passed.")
    assert set(KNOTS)==set(range(5,39))
    vals = [(certify(m),m) for m in KNOTS]
    print("Largest finite upper bound and index",max(vals))
    print("Continuous upper bound",tail(Q(1,260)))
