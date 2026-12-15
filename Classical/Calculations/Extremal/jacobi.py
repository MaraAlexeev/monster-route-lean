# SPDX-License-Identifier: Apache-2.0
"""Exact short-trace certificate for Jacobi.md. Python 3.9+, no dependencies."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

d = 196883
ell = 21296876
g = 842609326
n = d*(d-1)//2 - ell
A = Q(13858,3)
b = 899

def edge(a,b):
    return (min(a,b),max(a,b))

def close(edges):
    # Nodes of degree 2 identify two legs. Nodes of degree 3 are sqrt(3) F.
    adj = defaultdict(list)
    for v,w in edges:
        adj[v].append(w)
        adj[w].append(v)
    circles = 0
    for i in list(adj):
        if len(adj[i]) == 2:
            a,b = adj.pop(i)
            if a == i:
                assert b == i
                circles += 1
            else:
                adj[a].remove(i)
                adj[b].remove(i)
                adj[a].append(b)
                adj[b].append(a)
    assert all(len(adj[i]) == 3 for i in adj)
    if any(i in adj[i] for i in adj):
        return 0
    labels = {v:i for i,v in enumerate(sorted(adj))}
    graph = tuple(sorted((labels[v],labels[w]) for v in adj for w in adj[v] if v<w))
    return d**circles * evaluate(graph)

@lru_cache(None)
def evaluate(graph):
    if not graph:
        return 1
    adj = defaultdict(list)
    for v,w in graph:
        adj[v].append(w)
        adj[w].append(v)
    # Find a cycle of length 2, 3 or 4. Its old vertices will now have
    # degree one and are retained as labels for the external legs.
    for v,N in adj.items():
        for w,z in combinations(N,2):
            if w == z:
                ext = list(graph)
                ext.remove(edge(v,w))
                ext.remove(edge(v,w))
                return 13858*close(ext+[(v,w)])
    for v,N in adj.items():
        for w,z in combinations(N,2):
            if z in adj[w]:
                ext = list(graph)
                for e in [(v,w),(w,z),(z,v)]:
                    ext.remove(edge(*e))
                h = len(adj)
                return 2697*close(ext+[(v,h),(w,h),(z,h)])
    for v,N in adj.items():
        for w,z in combinations(N,2):
            for t in adj[w]:
                if t != v and t in adj[z]:
                    ext = list(graph)
                    for e in [(v,w),(w,t),(t,z),(z,v)]:
                        ext.remove(edge(*e))
                    h = len(adj)
                    def term(a,b,c,p,q):
                        return (p*close(ext+[(v,h),(a,h),(h,h+1),(b,h+1),(c,h+1)])
                                +q*close(ext+[(v,a),(b,c)]))
                    return term(w,t,z,496,965)+term(z,w,t,496,965)+term(t,w,z,-348,120)
    raise AssertionError(('no cycle through length four',graph))

def projector(a,b,c,d,v,all_skew=False):
    # Matrix entries for the orthogonal projection onto L or onto all skew matrices.
    for i,j,sign in ((c,d,1),(d,c,-1)):
        yield Q(sign,2 if all_skew else 1692),[(a,i),(b,j)]
        if not all_skew:
            yield Q(sign,1692),[(a,v),(i,v),(b,v+1),(j,v+1),(v,v+1)]

def contract(fixed,terms):
    return sum(prod(q for q,edges in t)*close(fixed+[e for q,edges in t for e in edges])
               for t in product(*terms))

def moment(k):
    # tr((564 swap_12 Q_23)^k). At step i, (a_i,a_{i-1},b_i)
    # goes to (a_{i+1},a_i,b_{i+1}), with indices cyclic mod k.
    terms = [projector((i-1)%k,k+i,(i+1)%k,k+(i+1)%k,2*k+2*i) for i in range(k)]
    return 564**k * contract([],terms)

def sandwich(k,all_skew):
    # tr(P_D Delta* J^k Delta) for D all skew or L. Delta uses
    # 2 Q_23(F_i D) since D is skew and the projection is alternating.
    # Tensor entering projection i has labels 3i,3i+1,3i+2.
    # Previous spectator becomes second input of the next projection.
    left,right,a,b,u,v = range(3*k+3,3*k+9)
    fixed = [(a,0),(a,1),(a,left),(b,3*k),(b,u),(b,right)]
    terms = [projector(left,2,right,v,left+6,all_skew)]
    for i in range(k+1):
        out1,out2 = (3*i+3,3*i+5) if i<k else (u,v)
        terms.append(projector(3*i+1,3*i+2,out1,out2,left+10+2*i))
        if i<k:
            fixed.append((3*i,3*i+4))
    return Q(4,3)*564**k * contract(fixed,terms)

def check():
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    # Gamma and Delta square norms per unit vector.
    for name,eta,t,m,j,expected in [
            ('scalar',1,A,0,d,0),('F',1,b,A,0,Q(1047800,141)),
            ('G',1,Q(155,3),0,0,Q(10224,47)),('W',1,-Q(7,3),0,0,0),
            ('L',-1,Q(845,3),0,0,Q(254852,141)),('N',-1,-Q(1,3),0,0,Q(1240,141))]:
        cross = (Q(992,3)*t-116*m+Q(1930,9)+Q(40,3)*j) if eta==1 else 0
        norm = ((A-eta*t)/3 + b*t-eta*cross)/141
        assert norm == expected
        print(name,'squared norm',norm)
        if eta == -1:
            full = 2*(A-t)
            gap = full-4*t*t/A-(2*b*t+Q(7,3)*full-Q(8,41)*4*t*t)/54
            assert gap == (0 if name=='L' else Q(4487560,507))
            print(name,'leakage',gap)
    for k in range(2):
        y = sandwich(k,False)
        z = sandwich(k,True)-y
        assert y == ell*Q(254852,141)*(-408)**k
        assert z == n*Q(1240,141)*(-126)**k
        print('sandwich',k,y,z)
    total = sandwich(2,True)
    assert total == ell*Q(254852,141)*408**2+n*Q(1240,141)*126**2
    print('combined sandwich',2,total)
    spectrum = [(282,d+g),(-408,ell),(-126,n),(-2,3879214937598),(34,293553734298)]
    for k in range(5):
        obs = moment(k) if k else d*ell
        assert obs == sum(m*t**k for t,m in spectrum)
        print('trace',k,obs)
    for t,m,j in [(61008,0,d),(3720,A,0),(-52,0,0),(2,0,0)]:
        assert t*t+50*t-104 == 18920*j+3036*m
    radius = 2*A/(d+2)
    assert radius == Q(164,3495)
    rank_bound = 61008**2/(19024+3036*radius)
    assert rank_bound == Q(11845720,61)
    rank = -(-rank_bound.numerator//rank_bound.denominator)
    tangent = comb(d,3)-comb(d-rank,3)-(d*ell-d-g)
    assert rank == 194193 and tangent == 1267745082941702
    assert (d-1)*(d-2)>6*(d+ell)
    print('one direction, tangent codimension at least',tangent)
    c = min((1-Q(t,282))/3 for t,m in spectrum if t != 282)
    assert c == Q(124,423)
    def p(t):
        return (1-Q(t,282))/3 - 4*Q(t,564)**2/(9*c)
    assert [p(t) for t,m in spectrum] == [
        -Q(47,124), Q(97,4371), Q(7109,17484), Q(5869,17484), Q(107,372)]
    upper = Q(n,d)*sum(max(0,p(34)-p(t))*m for t,m in spectrum)/p(34)
    assert int(upper) == 194017926875886
    bound = ell*n-int(upper)
    assert bound == 412114833062889766 and 10000*bound > 9995*ell*n
    print('all slices, tangent codimension at least',bound)
    print('All checks passed using cycles through length four.')

if __name__ == '__main__':
    check()
