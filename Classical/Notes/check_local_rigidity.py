"""Exact contraction certificate for Local-algebra-next.md. Standard library only.

An index string abc denotes the symmetric tensor f_abc. The first argument
of reduce_word marks the unique differentiated tensor h. External indices
are freely symmetrized. Repeated indices denote metric contractions.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from functools import lru_cache

N=196883
A=Q(4620)-Q(2,3)
B=Q(899)
a,b=Q(496,3),Q(-116)
m,n=Q(965,9),Q(40,3)
one=Q(1)
# Trace RHS in the traceless space. Internal labels are -1,-2, and
# factors of length two are metrics. For k=5 the alternating part is omitted.
def rhs(I):
    if len(I)==2:
        yield A,[I]
    if len(I)==3:
        yield B,[I]
    if len(I)==4:
        i,j,k,l=I
        for x,y,z,u,v in [(j,k,l,a,m),(k,j,l,b,n),(l,k,j,a,m)]:
            yield u,[[i,x,-1],[y,z,-1]]
            yield v,[[i,x],[y,z]]
    if len(I)==5:
        for r in range(5):
            i,j,k,l,t=I[r:]+I[:r]
            for x,y,z,w,u in [(i,j,l,t,Q(89,3)),(i,l,j,t,Q(4)),(i,t,j,l,Q(-22))]:
                yield u,[[x,y,-1],[-1,k,-2],[-2,z,w]]
            yield Q(185,9),[[i,j],[k,l,t]]
            yield Q(10,3),[[i,k],[j,l,t]]

def diagram(edge_string):
    # vertices 0=h and then 1,2,...=f. Give each edge its own index.
    E=edge_string.split()
    k=max([0]+[int(i) for pair in E for i in pair])+1
    w=[[] for _ in range(k)]
    for j,pair in enumerate(E):
        for i in pair:w[int(i)].append(5+j)
    lo=1
    for z in w:
        while len(z)<3:z.append(lo);lo+=1
    assert lo==4
    return w

basis={
    'H':'',
    'X':'01 02 12',
    'Y':'01 02 03 12 23 34',
    'Z':'01 02 03 13 24 34',
    'W':'01 02 03 14 24 34',
    'T':'01 02 03 16 24 26 35 36 45'
}
# Adjacency key ignores the order of the external slots. It remembers
# multiplicities of internal edges. Internal vertices of the same degree
# can be permuted, with h fixed.
def key(h,F):
    D=[set(h)]+[set(x) for x in F]
    deg=[sum(len(x&y) for y in D if y is not x) for x in D]
    return max(tuple(len(D[i]&D[j]) for i,j in combinations((0,)+p,2))
               for p in permutations(range(1,len(D)))
               if [deg[i] for i in p]==sorted(deg[1:]))
target={key(w[0],w[1:]):label for label,s in basis.items() for w in [diagram(s)]}
assert len(target)==6
orbits=tuple(basis)+('f',)
zero=(Q(0),)*len(orbits)
def add(U,V,scale=1):
    return tuple(u+scale*v for u,v in zip(U,V))
def vector(**kw):
    return tuple(Q(kw.get(i,0)) for i in orbits)
def positive_indices(W):
    return [[i if i>=0 else 500-i for i in word] for word in W]

def reduce_word(h,F,G=()):
    # External labels 1,2,3 are never summed. Eliminate metric factors.
    W=[list(z) for z in F]+([list(h)] if h else [])
    G=list(G)
    scalar=one
    while G:
        i,j=G.pop()
        if i==j:
            scalar*=N
            continue
        if i>j:i,j=j,i
        if j<=3:
            # The expression now factors through a single free leg.
            # Reduce the remaining two-point metric times diagram without
            # looking it up as a target. In this certificate it always vanishes.
            continue
        W=[[i if x==j else x for x in z] for z in W]
        G=[[i if x==j else x for x in z] for z in G]
    if any(len(set(z))<3 for z in W):return zero
    H=tuple(sorted(W.pop())) if h else ()
    if H and any(len(set(H)&set(z))>=2 for z in W):return zero
    return add(zero,rec(H,tuple(sorted(tuple(sorted(z)) for z in W))),scalar)

def wheels(F):
    for k in (2,3,4):
        for C in combinations(range(len(F)),k):
            for p in permutations(C[1:]):
                c=(C[0],)+p
                if k>2 and c[1]>c[-1]:continue
                for ee in product(*(set(F[i])&set(F[j]) for i,j in zip(c,c[1:]+c[:1]))):
                    if len(set(ee))<k:continue
                    I=[next(iter(set(F[i])-{ee[j-1],ee[j]})) for j,i in enumerate(c)]
                    yield I,[z for i,z in enumerate(F) if i not in C]
                    break

@lru_cache(None)
def rec(h,F):
    # Test every first cycle reduction, including distinct orientations of
    # a square. This checks independence of the path taken in each case.
    results=[]
    for I,rest in wheels(F):
        r=zero
        unused=max([3]+list(h)+sum(map(list,F),[]))
        for coef,terms in rhs(I):
            fresh=[[x if x>=0 else unused-x for x in z] for z in terms]
            ff=[z for z in fresh if len(z)==3]
            gg=[z for z in fresh if len(z)==2]
            r=add(r,reduce_word(h,rest+ff,gg),coef)
        results.append(r)
    if results:
        assert all(x==results[0] for x in results)
        return results[0]
    if not h:
        assert len(F)==1 and set(F[0])=={1,2,3}
        return vector(f=1)
    assert all(sum(z.count(i) for z in (h,)+F)==1 for i in (1,2,3))
    return vector(**{target[key(h,F)]:1})

def product_rule(terms,rest):
    terms=positive_indices(terms)
    r=zero
    for i,z in enumerate(terms):
        if len(z)==2:continue
        ff=rest+[y for j,y in enumerate(terms) if j!=i and len(y)==3]
        gg=[y for y in terms if len(y)==2]
        r=add(r,reduce_word(z,ff,gg))
    return r
def wheel(I):
    return [[100+i,100+((i+1)%len(I)),x] for i,x in enumerate(I)]
def identity(I,rest):
    r=product_rule(wheel(I),rest)
    for c,t in rhs(I):r=add(r,product_rule(t,rest),-c)
    return r
def relation(edges,cycle):
    w=diagram(edges)
    c=list(map(int,cycle))
    ports=[next(iter(set(w[j])-set(w[c[i-1]])-set(w[c[(i+1)%len(c)]])))
           for i,j in enumerate(c)]
    rest=[z for i,z in enumerate(w) if i not in c]
    r=identity(ports,rest)
    if len(c)==5:
        ports[0],ports[1]=ports[1],ports[0]
        r=add(r,identity(ports,rest))
        r=add(zero,r,-1)
    return r

def tests():
    # Independent consistency checks. Closing two slots of the five-cycle
    # kills its alternating term. Adjacent and opposite contractions test
    # different coefficients. Both sides reduce to a multiple of f.
    for ports in ([4,4,1,2,3],[4,1,4,2,3]):
        v=reduce_word(None,wheel(ports))
        r=zero
        for c,t in rhs(ports):
            terms=positive_indices(t)
            r=add(r,reduce_word(None,[z for z in terms if len(z)==3],[z for z in terms if len(z)==2]),c)
        print('Closed fifth wheel',ports,v[-1],r[-1])
        assert v==r and v!=zero
    # Test the fifth formula on a projected Ising axis via its actual spectrum.
    # x=e-omega/48. Compression of R_x to X has eigenvalue 23/12
    # along x and eigenvalues h-1/24 elsewhere.
    norm=Q(1,4)-Q(12,48**2)
    lam=Q(23,12)
    actual=lam**5+96255*(-Q(1,24))**5+96256*(Q(1,16)-Q(1,24))**5+4371*(Q(1,2)-Q(1,24))**5
    predicted=sum(c*(lam**3*norm if len(t)==3 else lam*norm**2) for c,t in rhs([1]*5))
    print('Projected Ising fifth moment',actual,predicted)
    assert actual==predicted

if __name__=='__main__':
    tests()
    rows=[
      ('01 02 12','012',vector(X=3,H=-899)),
      ('01 02 12 14 24 34','012',vector(Y=2)),
      ('01 02 12 13 24 34','012',vector(Z=2,X=-Q(2549,3),H=Q(1085,9))),
      ('01 02 13 14 23 24','0132',vector(W=2,H=Q(4826444,9))),
      ('01 02 03 14 25 26 35 36 46','0253',vector(T=2,X=Q(4826444,9))),
      ('01 02 14 25 26 35 36 45 46','01452',
       vector(X=Q(10186924,9),Z=-1364,T=-2,H=-Q(12033520112,27),Y=Q(356,3),W=Q(202,3)))]
    values=[one]
    for edges,c,expected in rows:
        got=relation(edges,c)
        print(c,dict((i,v) for i,v in zip(orbits,got) if v))
        assert got==expected
        reduced=sum(x*y for x,y in zip(values,got))
        if len(values)<6:values.append(-reduced/got[len(values)])
    assert reduced==-137417280
    print('Final coefficient',reduced)
