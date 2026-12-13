# SPDX-License-Identifier: Apache-2.0
"""Small examples for the fixed-pair search. Python 3.9+, no dependencies."""
from itertools import combinations_with_replacement, product, permutations
from random import Random


def run(p=5, m=3):
    d = p*m
    I = [[int(i == j) for j in range(d)] for i in range(d)]

    def add(A, B, c=1):
        return [[(a+c*b) % p for a, b in zip(r, s)] for r, s in zip(A, B)]

    def transpose(A):
        return list(zip(*A))

    def times(A, B):
        t = transpose(B)
        return [[sum(x*y for x, y in zip(r, s)) % p for s in t] for r in A]

    def flatten(A):
        return [v for r in A for v in r]

    def rank(rows):
        pivots = {}
        for r in rows:
            v = list(r)
            for i in range(len(v)):
                if v[i] % p:
                    if i in pivots:
                        v = [(a-v[i]*b) % p for a, b in zip(v, pivots[i])]
                    else:
                        pivots[i] = [a*pow(v[i], -1, p) % p for a in v]
                        break
        return len(pivots)

    def shift(i, r=1):
        return (i//p)*p + (i+r) % p

    g = [[int(i == shift(j)) for j in range(d)] for i in range(d)]
    N = add(g, I, -1)
    W = [[int(i//p == j) for i in range(d)] for j in range(m)]
    rng = Random(3307)

    def example():
        f = [[[0]*d for _ in range(d)] for _ in range(d)]
        seen = set()
        for idx in combinations_with_replacement(range(d), 3):
            if idx in seen:
                continue
            a = rng.randrange(p)
            for r in range(p):
                triple = tuple(shift(i, r) for i in idx)
                seen.add(tuple(sorted(triple)))
                for i, j, k in permutations(triple):
                    f[i][j][k] = a
        return f

    def fixed_slices(f):
        return [[[sum(f[i][j][k] for i in range(h*p, h*p+p)) % p
                  for k in range(d)] for j in range(d)] for h in range(m)]

    def commute(A, B):
        return add(times(A, B), times(B, A), -1)

    def powers(T, n):
        out = [I]
        for _ in range(n-1):
            out.append(times(T, out[-1]))
        return out

    for trial in range(1, 101):
        cubic = example()
        X, Y, *_ = fixed_slices(cubic)
        C = commute(X, Y)
        basis = powers(C, d)
        if rank(map(flatten, basis)) != d:
            continue
        # One polynomial in C per column. Commuting with X,Y is linear.
        if rank([flatten(commute(a,X))+flatten(commute(a,Y))
                 for a in basis]) == d-p:
            break
    else:
        raise AssertionError("No example")
    print("p, m, trial, degree, common commutant dimension", p, m, trial, d, p)
    # Determine q from the action on W. All blocks of N have length p.
    M = [[sum(C[p*i][p*j:p*j+p]) % p for j in range(m)] for i in range(m)]
    assert times(C,transpose(W)) == times(transpose(W),M)
    # For m=3 the characteristic polynomial of a skew matrix is z^3+bz.
    assert m == 3 and all((M[i][j]+M[j][i]) % p == 0
                          for i,j in product(range(m),repeat=2))
    b = sum(M[i][j]**2 for i in range(m) for j in range(i+1,m)) % p
    Q = add(basis[3], C, b)
    assert rank(Q) == d-m and rank(times(Q, transpose(W))) == 0
    print("q(z) = z^3 +", b, "z, nullity of q(C)", d-rank(Q))
    # A rank-one change kills all fixed arguments. It preserves the pair
    # search inputs, the commutator and the recovered space.
    l = [int(i==0)-int(i==1) for i in range(d)]
    changed = [[[(cubic[i][j][k]+l[i]*l[j]*l[k]) % p for k in range(d)]
                for j in range(d)] for i in range(d)]
    assert fixed_slices(cubic) == fixed_slices(changed)
    assert rank([flatten(a) for a in powers(N,p)]) == p
    # The entire common commutant is k[N], by dimension and inclusion.
    B = powers(N,p)
    assert all(not any(flatten(commute(a,T))) for a in B for T in (X,Y))

    def preserves(h, f):
        # Orthogonal h preserves f iff h F_i = F_{h e_i} h on every basis vector.
        for i, col in enumerate(transpose(h)):
            A = [[sum(c*r[j][k] for c,r in zip(col,f)) % p
                  for k in range(d)] for j in range(d)]
            if times(h,f[i]) != times(A,h):
                return False
        return True

    before, after = [], []
    for coeff in product(range(p), repeat=p-1):
        h = I
        for c, a in zip(coeff,B[1:]):
            h = add(h,a,c)
        if times(h,transpose(h)) != I:
            continue
        if preserves(h,cubic):
            before.append(h)
        if preserves(h,changed):
            after.append(h)
    print("Stabilizers fixing the pair before and after", len(before), len(after))
    assert len(before) == p and all(h in before for h in powers(g,p))
    assert after == [I]



def recurrence_tests():
    """Check the gcd criterion on the tridiagonal family, including the target sizes."""
    for p in (3, 5, 7, 47, 59, 71):
        n = (196883//p if p >= 47 else 21)
        # q_j modulo z^2+1 in the ring F_p[z]/(z^2+1).
        a, b = (1, 0), (0, 1)
        for j in range(2, n+1):
            a, b = b, ((a[0]-b[1]) % p, (a[1]+b[0]) % p)
            assert (b == (0, 0)) == (j % 3 == 2)
            assert (b[0]*b[1]) % p == 0
        if p >= 47:
            assert n % 3 == 1 and p*n == 196883
            print("Full size p, m, q_m mod (z^2+1)",p,n,b)

    # Direct small instances, using the slight modification making tr F=0.
    for p in (3,5,7):
        for m in (3,4,6,7,10):
            n = p*m
            v = lambda i,r: (i-1)*p+(r % p)
            T = {}
            def add_entry(a,b,c,weight):
                for idx in set(permutations((a,b,c))):
                    T[idx] = (T.get(idx,0) + weight) % p
            B = -2-m//2
            for r in range(p):
                a,b,c = [v(i,r) for i in range(1,4)]
                add_entry(a,a,a,2)
                for i in range(2,m+1,2):
                    add_entry(a,v(i,r),v(i,r),1)
                for i in range(2,m):
                    add_entry(b,v(i,r),v(i+1,r),(-1)**i)
                add_entry(a,b,c,1)
                add_entry(a,v(2,r+1),v(3,r+1),-1)
                add_entry(c,c,c,-1)
                add_entry(a,c,c,B)
                add_entry(a,c,v(3,r+1),-B*pow(2,-1,p))
            for i,j,k in T:
                shift = lambda j: j-j%p+(j+1)%p
                assert T[(i,j,k)] == T[(shift(i),shift(j),shift(k))]
            assert all(sum(T.get((i,j,j),0) for j in range(n)) % p == 0
                       for i in range(n))
            def mult(block,x):
                out = [0]*n
                for (i,j,k),t in T.items():
                    if i//p == block:
                        out[k] += t*x[j]
                return [a % p for a in out]
            z = [1]+[0]*(n-1)
            pivots = {}
            for _ in range(n):
                row = z[:]
                for i in range(n):
                    if row[i]:
                        if i in pivots:
                            row = [(a-row[i]*b)%p for a,b in zip(row,pivots[i])]
                        else:
                            pivots[i] = [a*pow(row[i],-1,p)%p for a in row]
                            break
                z = [(a-b)%p for a,b in zip(mult(0,mult(1,z)),mult(1,mult(0,z)))]
            assert len(pivots) == n
    print("15 small traceless cyclic examples passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for field in (3,5):
        run(field)
    recurrence_tests()
