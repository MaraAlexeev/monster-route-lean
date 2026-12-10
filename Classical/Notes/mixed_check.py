"""Derive the mixed trace coefficients on primary inputs by sphere residues.
All arithmetic is exact. See Sphere.md for the derivation and conventions.
"""
from five_point_check import K,cache,comps,F,product,prod
from math import comb

def calculate(n,edges):
    # edges (i,j,e) mean (z_i-z_j)^(-e), zero-based
    @cache
    def series(d,removed=-1):
        b=list(d);pairs=[];sign=1
        for i,j,e in edges:
            if i==removed or (j!=removed and i>j):
                i,j=j,i;sign*=(-1)**e
            b[i]+=e
            if j!=removed:pairs.append((i,j,e))
        return sign*coeff(tuple(b),tuple(sorted(pairs)))

    @cache
    def coeff(b,pairs):
        if not pairs:return int(not any(b))
        i=pairs[0][0]
        if any(b[:i]) or b[i]>0:return 0
        m=sum(a==i for a,j,e in pairs)
        ans=0
        for t in comps(-b[i],m):
            c=list(b);c[i]=0;v=1
            for k,(_,j,e) in zip(t,pairs):
                c[j]-=k;v*=comb(e+k-1,k)
            ans+=v*coeff(tuple(c),pairs[m:])
        return ans

    @cache
    def ward(w,d):
        if d[0]>-4:return 0
        if not w:return series(d)
        m=int(w[0],16)
        return sum((m-2-a)*ward(w[1:],d[:i]+(a+m,)+d[i+1:]) for i,a in enumerate(d))

    origin=0
    for r in product(range(3),repeat=n):
        terms=K[2*n-sum(r)]
        d=tuple(j-4 for j in r)
        origin+=prod((1,-2,1)[j] for j in r)*sum(c*ward(w,d) for w,c in terms.items())
    poles=0
    for i in range(n):
        for r in product(range(3),repeat=n):
            if r[i] or sum(r)!=2:continue
            d=tuple(0 if j==i else -2-r[j] for j in range(n))
            poles+=prod((1,-2,1)[k] for k in r)*series(d,i)
    return origin-poles

def tri(a,b,c):return [(a,b,2),(b,c,2),(c,a,2)]
def four(a,b,c,d):
    return [(a,b,2),(c,d,2)]+[(i,j,1) for i in (a,b) for j in (c,d)]
def tree(a,b,c,d,e):
    return [(a,b,2),(d,e,2)]+[(c,j,1) for j in (a,b,d,e)]+[(a,d,1),(b,e,1)]
def test(name,v,t):
    print(name,v)
    assert v==t,(name,v,t)
if __name__=='__main__':
    test('two',calculate(2,[(0,1,4)]),4620)
    test('three',calculate(3,tri(0,1,2)),900)
    for j in (1,2,3):
        a,b=sorted({1,2,3}-{j})
        test('four metric '+str(j),calculate(4,[(0,j,4),(a,b,4)]),52)
        test('four tree '+str(j),calculate(4,four(0,j,a,b)),(-116 if j==2 else 166))
    for j in (1,2):
        test('five metric '+str(j),calculate(5,[(0,j,4)]+tri(*sorted({1,2,3,4}-{j}))),8)
    for word,t in [('01234',30),('03214',4),('04213',-22)]:
        a,b,c,d,e=map(int,word)
        # After merging a,b the four-point cross factors run from
        # the merged point and c to d,e. Both terms have positive sign.
        v=(calculate(5,tree(a,b,c,d,e))+calculate(5,tree(a,b,c,e,d)))/F(2)
        test('five tree '+word,v,t)
    test('alternating',calculate(5,[(i,j,1) for i in range(5) for j in range(i+1,5)]),26)
    from itertools import combinations
    U=set(range(5))
    for i,j in combinations(range(5),2):
        assert calculate(5,[(i,j,4)]+tri(*sorted(U-{i,j})))==8
    for c in range(5):
        for word,t in [('01234',30),('03214',4),('04213',-22)]:
            a,b,k,d,e=((int(i)+c)%5 for i in word)
            x=calculate(5,tree(a,b,k,d,e))
            y=calculate(5,tree(a,b,k,e,d))
            assert x+y==2*t and abs(x-y)==26
    print('All ten pair/triangle and fifteen symmetrized tree placements passed.')
