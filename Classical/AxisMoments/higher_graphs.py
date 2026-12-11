# SPDX-License-Identifier: Apache-2.0
"""Small closed cubic graphs from short traces, then a two-pentagon identity.
Uses the normalization of independent_hexagon. No supplied graph values.
"""
from independent_hexagon import Q,D,fold,cycle,rules,tree,n,b,trace,norm_sq,projection
from itertools import permutations,combinations
from functools import lru_cache
from collections import Counter,deque
from math import factorial

# Canonical labeling from the project's earlier diagram_search.py
def frozen(A):
    return tuple(tuple(sorted(z)) for z in A)


def cycles(A, g):
    for start in range(len(A)):
        def go(path):
            if len(path) == g:
                if start in A[path[-1]] and path[1] < path[-1]:
                    yield path
                return
            for k in A[path[-1]]:
                if k > start and k not in path:
                    yield from go(path + (k,))
        yield from go((start,))


def short(A, g):
    return any(next(cycles(A, k), None) for k in range(3, g))


def ports(A, P):
    # Applied only to chordless cycles.
    return tuple(next(k for k in A[v] if k not in P) for v in P)


def direct(A):
    for P in cycles(A, 5):
        if any(a in A[b] for a, b in combinations(ports(A, P), 2)):
            return True
    return False


def canon(A):
    """Canonical adjacency list and ALL maps to it, by equitable refinement.
    Split cells by neighbor colors. Individualize every possible vertex of
    the first smallest nonsingleton cell. Ties at the minimum give the maps.
    """
    def visit(part):
        while True:
            color = {v:i for i, z in enumerate(part) for v in z}
            finer = []
            for z in part:
                if len(z) == 1:
                    finer.append(z)
                    continue
                buckets = {}
                for v in z:
                    key = tuple(sorted(color[w] for w in A[v]))
                    buckets.setdefault(key, []).append(v)
                finer.extend(buckets[k] for k in sorted(buckets))
            if len(finer) == len(part):
                break
            part = finer
        if len(part) == len(A):
            yield (frozen([[color[w] for w in A[z[0]]] for z in part]),
                   tuple(color[i] for i in range(len(A))))
            return
        _, i = min((len(z),i) for i,z in enumerate(part) if len(z) > 1)
        z = part[i]
        for x in z:
            yield from visit(part[:i] + [[x], [y for y in z if y != x]] + part[i+1:])
    best, maps = None, []
    for graph, g in visit([range(len(A))]):
        if best is None or graph < best:
            best, maps = graph, []
        if graph == best:
            maps.append(g)
    return best, maps

def adjacency(g):
    a=[[] for i in range(max(max(e) for e in g)+1)]
    for i,j in g:
        a[i].append(j)
        a[j].append(i)
    return a

def edges(a):
    return [(i,j) for i,l in enumerate(a) for j in l if i<j]


@lru_cache(None)
def canonical(g):
    return canon(adjacency(g))[0]


def short_path(g):
    a=adjacency(g)
    for x,ys in enumerate(a):
        if len(set(ys))<3:
            return [x,next(y for y in ys if ys.count(y)>1)]
    for x,ys in enumerate(a):
        for y,z in combinations(ys,2):
            if z in a[y]:return [y,x,z]
    for x,ys in enumerate(a):
        for y,z in combinations(ys,2):
            for w in a[y]:
                if w!=x and w in a[z]:return [y,x,z,w]
    return None


def close(raw):
    s,g=fold(raw)
    if not s:return 0
    return s*evaluate(g)


def exterior(g,seq):
    r=list(g)
    for a,c in cycle(list(seq)):
        r.remove((min(a,c),max(a,c)))
    return r


def expansion(ext,seq):
    def label(q):return seq[-q-1] if q<0 else q+100
    return sum(coeff*close(ext+[(label(u),label(v)) for u,v in desc])
               for desc,coeff in rules[len(seq)].items())


@lru_cache(250000)
def evaluate(g):
    if not g:return 1
    path=short_path(g)
    if path:
        return expansion(exterior(g,path),path)
    return hard(canonical(g))


def moves(a):
    # A swap negates the pentagon modulo the two lower trace expressions.
    g=edges(a)
    for path in cycles(a,5):
        ext=exterior(g,path)
        for i,j in combinations(range(5),2):
            sw=list(path)
            sw[i],sw[j]=sw[j],sw[i]
            s,h=fold(ext+cycle(sw))
            assert s==1
            yield h,(ext,path,sw)


def cost(step):
    ext,path,sw=step
    return expansion(ext,path)+expansion(ext,sw)


special={}

@lru_cache(None)
def hard(a):
    if a in special:return special[a]
    # Breadth-first search for an elimination using transpositions.
    # State identity: original = offset + sign * current.
    if next(cycles(a,5),None) is None:
        return special[a]
    seen={a:(0,1)}
    pending=deque([a])
    while pending:
        x=pending.popleft()
        off,s=seen[x]
        candidates=list(moves(x))
        for h,step in candidates:
            if short_path(h):
                return off+s*(cost(step)-evaluate(h))
        for h,step in candidates:
            y=canonical(h)
            if y in special:return off+s*(cost(step)-special[y])
            if y in seen:
                oh,sh=seen[y]
                if s==sh:
                    v=off+oh+s*cost(step)
                    assert v%2==0
                    return v//2
            else:
                seen[y]=(off+s*cost(step),-s)
                pending.append(y)
    raise ValueError('unreduced pentagon',a)


def overlap(ext, perm):
    # Two paths each with three interior vertices and a common closing edge.
    # Average independently over a swap on each path. Expand from both sides.
    def half(q):
        left,right=q[:3],q[3:]
        vals=0
        for i,j in [(0,1),(1,0)]:
            for k,l in [(0,1),(1,0)]:
                path=[60,left[i],left[j],left[2],61]
                sec=ext+[(60,50),(50,51),(51,52),(52,61),
                         (50,right[k]),(51,right[l]),(52,right[2])]
                vals+=expansion(sec,path)
        return vals
    return half(perm)-half(perm[3:]+perm[:3])


def calibrate(size):
    assert size in (14,16)
    m=size//2
    raw=[(i,m+(i+j)%m) for i in range(m) for j in (0,1,3)]
    a=canonical(tuple(sorted(raw)))
    assert not short(a,6)
    path=next(cycles(a,6))
    ext=exterior(edges(a),path)
    def insert(t,p):
        hard.cache_clear()
        evaluate.cache_clear()
        special[a]=t
        return overlap(ext,p)
    for p in permutations(path):
        if p[0]!=path[0]:break
        if p[0]>p[1] or p[3]>p[4]:continue
        q=insert(0,p)
        slope=insert(1,p)-q
        if slope:
            assert (-q)%slope==0
            answer=(-q)//slope
            assert insert(answer,p)==0
            return answer,p,slope
        assert not q
    raise ValueError("Failed calibration")


if __name__=='__main__':
    for k in [14,16]:
        print(k,calibrate(k))
