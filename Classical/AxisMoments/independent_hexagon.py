# SPDX-License-Identifier: Apache-2.0
"""Standalone exact review. Run with python3 -B independent_hexagon.py.

Scale the cubic tensor by sqrt(3), making the normalized stress direction a
unit. Construct the trace replacements from Matsuo, Corollary 4.1, by summing
over stress versus primary choices of the interior edges. Only integer graph
values need be computed. No local imports, graph files or caches are used.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, combinations, product
from math import comb, factorial

D = 196883
P = (256, 32, 0, 13, 4, 8, 4, 6, 5)
R = (256, 256, 256, 13, 4, 0, 32, 6, 13)
# Breuer, Magaard & Wilson, Table 1
sizes = (1, 27143910000, 11707448673375, 2031941058560000,
         91569524834304000, 1102935324621312000, 1254793905192960000,
         30434513446055706624, 64353605265653760000)
N = sum(sizes)
n, b = Q(47,192), Q(23,12)
spectrum = {b: 1, Q(-1,24):96255, Q(11,24):4371, Q(1,48):96256}


def compatible_labels():
    """No class-name identification needed. The zero first moment
    requires the mean of p to be 16/3, with p=256 on the diagonal only.
    """
    partial = defaultdict(list)
    choices = sorted(set(P[1:]))
    for left in product(choices,repeat=4):
        partial[sum(x*m for x,m in zip(left,sizes[1:5]))].append(left)
    for right in product(choices,repeat=4):
        rest = Q(16*N,3)-256-sum(x*m for x,m in zip(right,sizes[5:]))
        for left in partial.get(rest,()):
            yield (256,)+left+right


def norm_sq(k):
    return sum(c*(Q(p,1024)-Q(1,192))**k for p,c in zip(P,sizes))/N


def trace(k):
    return sum(m*t**k for t,m in spectrum.items())


def cycle(labels):
    return list(zip(labels, labels[1:]+labels[:1]))


def full_terms(k):
    """Coefficient and graph with external vertices -1,...,-k.
    The unspecified alternating term when k=5 is handled by comparison.
    """
    a, b0, c, d, e = -1,-2,-3,-4,-5
    if k == 2:
        yield 3*4620, [(a,b0)]
    if k == 3:
        yield 3*900, [(a,0),(b0,0),(c,0)]
    if k == 4:
        for coeff,x,y,z in [(166,b0,c,d),(-116,c,b0,d),(166,d,b0,c)]:
            yield 3*coeff, [(a,0),(x,0),(0,1),(1,y),(1,z)]
            yield 9*52, [(a,x),(y,z)]
    if k == 5:
        for _ in range(5):
            for coeff,u,v,w in [(30,b0,d,e),(4,d,b0,e),(-22,e,b0,d)]:
                yield 3*coeff, [(a,0),(u,0),(0,1),(1,c),(1,2),(2,v),(2,w)]
            yield 9*8, [(a,b0),(0,c),(0,d),(0,e)]
            yield 9*8, [(a,c),(0,b0),(0,d),(0,e)]
            a,b0,c,d,e = b0,c,d,e,a


def fold(edges):
    """Suppress metric vertices. A pure metric circle gives D."""
    neighbors = defaultdict(list)
    for x,y in edges:
        neighbors[x].append(y)
        neighbors[y].append(x)
    scalar = 1
    for x in list(neighbors):
        if x >= 0 and len(neighbors[x]) == 2:
            y,z = neighbors.pop(x)
            if y == x:
                assert z == x
                scalar *= D
            else:
                neighbors[y].remove(x)
                neighbors[z].remove(x)
                neighbors[y].append(z)
                neighbors[z].append(y)
    labels = {x:i for i,x in enumerate(sorted(x for x in neighbors if x>=0))}
    normal = []
    for x,ys in neighbors.items():
        assert len(ys) == (1 if x<0 else 3)
        if x in ys:
            return 0, ()
        for y in ys:
            if x < y:
                normal.append((labels.get(x,x),labels.get(y,y)))
    return scalar, tuple(sorted(normal))


def primary_rules(k):
    """Expand full trees, then subtract all nonprimary visits in the trace.
    At a cubic 1, 2, or 3 stress slots yield metric, zero, or scalar 1.
    """
    rules = Counter()
    ring = cycle(list(range(k))) + [(i,-i-1) for i in range(k)]
    for factor,graph in list(full_terms(k)) + [(-1,ring)]:
        interior = [i for i,(x,y) in enumerate(graph) if min(x,y)>=0]
        for count in range(int(factor == -1),len(interior)+1):
            for deleted in combinations(interior,count):
                incidence = Counter(v for i in deleted for v in graph[i])
                if 2 in incidence.values():
                    continue
                s, model = fold(edge for i,edge in enumerate(graph) if i not in deleted)
                # Remove the arbitrary names of the at most three internal vertices.
                vertices = sorted({x for e in model for x in e if x>=0})
                def renamed(perm):
                    rename = dict(zip(vertices,perm))
                    return tuple(sorted(tuple(sorted(rename.get(x,x) for x in e))
                                        for e in model))
                model = min(renamed(p) for p in permutations(vertices))
                rules[model] += factor*s
    return {model:c for model,c in rules.items() if c}


rules = {k:primary_rules(k) for k in range(2,6)}


def on_axis(model):
    """Evaluate a normalized primary tree or forest at the original x.
    Divide out sqrt(3) for each cubic in the model externally.
    """
    t = len({v for edge in model for v in edge if v>=0})
    leaves = sum(v<0 for edge in model for v in edge)
    return n**((leaves-t)//2)*b**t, t


def short_cycle(g):
    adj = defaultdict(list)
    for x,y in g:
        if y in adj[x]:
            return [x,y]
        adj[x].append(y)
        adj[y].append(x)
    frontier = [[x] for x in adj]
    for k in range(1,6):
        new = []
        for path in frontier:
            for y in adj[path[-1]]:
                if k>=3 and y == path[0]:
                    return path
                if y > path[0] and y not in path:
                    new.append(path+[y])
        frontier = new
    raise ValueError("No short cycle",g)


def close(edges):
    s, g = fold(edges)
    return s*closed_cubic(g) if s else 0


def apply_rules(exterior, seq):
    total = 0
    for template,c in rules[len(seq)].items():
        def lift(v):
            return seq[-v-1] if v<0 else v+100
        total += c*close(exterior + [(lift(x),lift(y)) for x,y in template])
    return total


pentagons = Counter()


@lru_cache(None)
def closed_cubic(g):
    if not g:
        return 1
    path = short_cycle(g)
    exterior = list(g)
    for u,v in cycle(path):
        exterior.remove((min(u,v),max(u,v)))
    if len(path)<5:
        return apply_rules(exterior,path)

    # Compare the five-cycles modulo alternation. For each of the 12 cyclic
    # orders up to reflection having a short circuit, compute the putative
    # signed alternating remainder and demand exact agreement.
    answers = set()
    for perm in permutations(path[1:]):
        if perm[0]>perm[-1]:
            continue
        seq = path[:1]+list(perm)
        s, test = fold(exterior+cycle(seq))
        if len(short_cycle(test)) == 5:
            continue
        sign = (-1)**sum(path.index(i)>path.index(j) for i,j in combinations(seq,2))
        answers.add(sign*(s*closed_cubic(test) - apply_rules(exterior,seq)))
    assert len(answers)==1, answers
    result = apply_rules(exterior,path)+answers.pop()
    pentagons[(len(g)*2//3,result)] += 1
    return result


def tree(*nodes):
    """Each tuple of slots attaches to one vertex of a path."""
    return ([(i,i+1) for i in range(len(nodes)-1)] +
            [(i,-j) for i,slots in enumerate(nodes) for j in slots])


quintic = [[(-1,-2)]+tree((3,4,5)), tree((1,2),(3,),(4,5))]
sextic = [[(-1,-2),(-3,-4),(-5,-6)],
          [(-5,-6)]+tree((1,2),(3,4)),
          [(0,-j) for j in (1,2,3)]+[(1,-j) for j in (4,5,6)],
          tree((1,2),(3,),(4,),(5,6)),
          [(0,1),(0,2),(0,3)]+[((i+1)//2,-i) for i in range(1,7)],
          cycle(list(range(6)))+[(i,-i-1) for i in range(6)]]


def inner(k,left,right):
    total = 0
    for sigma in permutations(range(k)):
        def slot(v):
            return v if v>=0 else 30-v-1
        def permuted(v):
            return v+10 if v>=0 else 30+sigma[-v-1]
        total += close([(slot(a),slot(b0)) for a,b0 in left] +
                       [(permuted(a),permuted(b0)) for a,b0 in right])
    t = sum(len({v for edge in graph for v in edge if v>=0}) for graph in (left,right))
    return Q(total, factorial(k)*3**(t//2))


def projection(gram,vals,target):
    """Orthogonal elimination, tracking the final diagonal entry."""
    m = len(vals)
    mat = [r+[x] for r,x in zip(gram,vals)]+[vals+[target]]
    for i in range(m):
        pivot = mat[i][i]
        assert pivot>0
        for j in range(m+1):
            if i!=j:
                c = mat[j][i]/pivot
                mat[j] = [a-c*z for a,z in zip(mat[j],mat[i])]
    return [mat[i][-1]/mat[i][i] for i in range(m)], mat[m][m]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert N == 97239461142009186000
    assert list(compatible_labels()) == [P]
    assert comb(D+4,4)==62609997985855425495<N
    select = [p*(p-4)*(13*(p-8)*(p*p+12*p-192)-(43*p+106)*r) for p,r in zip(P,R)]
    assert select == [14046068736000]+8*[0]
    assert norm_sq(1)==0 and norm_sq(2)==n*n/D
    assert trace(0)==D and trace(1)==0
    for k in range(2,6):
        print("Scaled primary coefficients, k =",k,Counter(rules[k].values()))
        assert sum(c*y/3**((k-t)//2) for model,c in rules[k].items()
                   for y,t in [on_axis(model)]) == trace(k)
    petersen = cycle([0,1,2,3,4])+cycle([5,7,9,6,8])+[(i,i+5) for i in range(5)]
    assert Q(close(petersen),3**5) == Q(-78155392232087354080,81)
    assert close(petersen+[(20,20)]) == D*close(petersen)
    for k,graphs in [(5,quintic),(6,sextic)]:
        vals = [on_axis(g)[0] if g != sextic[-1] else trace(6) for g in graphs]
        gram = [[inner(k,x,y) for y in graphs] for x in graphs]
        assert gram == list(map(list, zip(*gram)))
        print("Degree",k,"squared norm",norm_sq(k),"axis values",*vals)
        for row in gram:
            print(*row)
        if k == 6:
            _,error = projection([r[:-1] for r in gram[:-1]],vals[:-1],norm_sq(k))
            print("Forest residual",error, "fraction",float(error/norm_sq(k)))
        coeffs,err = projection(gram,vals,norm_sq(k))
        print("Coefficients",*coeffs,"squared residual",err)
        assert err==0
    print("Girth-5 cases by vertex count and scaled value",pentagons)


if __name__ == "__main__":
    main()
