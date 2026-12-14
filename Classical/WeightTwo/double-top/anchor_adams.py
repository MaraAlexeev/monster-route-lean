"""Check word14.csv from signed Weyl characters. No claimant arithmetic imports."""
from collections import Counter
import csv
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from pathlib import Path

from genus_weyl import rows, datum, adjoint_square

if not __debug__:
    raise RuntimeError('Assertions required')


@lru_cache(None)
def flip_character(root):
    """Signed dimensions of Sym^2(ad) minus wedge^2(ad), by split eigenvalue."""
    letter,r = root[0],int(root[1:])
    lengths = {
       "B":[2]*(r-1)+[1], "C":[1]*(r-1)+[2], "F":[2,2,1,1], "G":[1,3]
    }.get(letter,[1]*r)
    # Dynkin weights of simple roots. Each undirected edge is a pair of nodes.
    edges = [(i,i+1) for i in range(r-1)]
    if letter in 'DE':
        edges[-1] = (r-3 if letter=='D' else r-4,r-1)
    alpha = [[2*int(i==j) for i in range(r)] for j in range(r)]
    for i,j in edges:
        alpha[i][j] = -max(1,lengths[i]//lengths[j])
        alpha[j][i] = -max(1,lengths[j]//lengths[i])
    def add(u,m,v):
        return tuple(a+m*b for a,b in zip(u,v))
    unit = [tuple(int(i==j) for i in range(r)) for j in range(r)]
    # Generate roots with both Dynkin labels and simple-root coordinates.
    roots = dict(zip(unit, map(tuple,alpha)))
    queue = list(roots)
    for v in queue:
        for i,k in enumerate(roots[v]):
            if k:
                w = add(v,-k,unit[i])
                if w not in roots:
                    roots[w] = add(roots[v],-k,alpha[i])
                    queue.append(w)
    assert len(roots)+r == adjoint_square(root)[0]
    denom_roots = [tuple(a*b for a,b in zip(v,lengths)) for v in roots if sum(v)>0]
    denom = prod(sum(v) for v in denom_roots)
    def dot(u,v):
        return sum(i*j for i,j in zip(u,v))
    def quadratic(v,labels):
        return Q(sum(a*b*(c+1) for a,b,c in zip(v,lengths,labels)),max(lengths))
    rho = (1,)*r
    theta = max(roots,key=sum)
    C = quadratic(theta,add(rho,1,roots[theta]))
    # Twined tensor character is the ordinary adjoint character at squared torus
    # coordinates. It has doubled roots with multiplicity one and zero r times.
    chars = Counter({(0,)*r:r})
    labels_by_weight = {(0,)*r:rho}
    for v,dyn in roots.items():
        mu = tuple(2*a for a in v)
        labels = add(rho,2,dyn)
        sign = 1
        while min(labels)<0:
            i = labels.index(min(labels))
            mu = add(mu,-labels[i],unit[i])
            labels = add(labels,-labels[i],alpha[i])
            sign *= -1
        if min(labels)>0:
            chars[mu] += sign
            labels_by_weight[mu] = labels
    signed = Counter()
    for v,c in chars.items():
        if c:
            labels = labels_by_weight[v]
            dim,rem = divmod(prod(dot(labels,a) for a in denom_roots),denom)
            assert not rem
            signed[quadratic(v,labels)/2-C] += dim*c
    assert sum(signed.values()) == len(roots)+r
    return signed


def independent_values(t,levels):
    if not t:
        return dict.fromkeys(range(2,14),0)
    combined,twined = Counter({0:t*t}),Counter({0:t})
    for (name,k),mult in levels.items():
        d,_,square = adjoint_square(name)
        combined[0] -= d*d*mult
        twined[0] -= d*mult
        for x,y in square.items():
            combined[x/k] += y*mult
        for x,y in flip_character(name).items():
            twined[x/k] += y*mult
    assert sum(combined.values()) == t*t and sum(twined.values()) == t
    # On Sym^2 only the trace line needs a separate shift by t.
    joint = Counter()
    for x in set(combined)|set(twined):
        for s in (1,-1):
            dim,rem = divmod(combined[x]+s*twined[x],2)
            assert not rem and dim>=0
            joint[s*(1+x),1+s-s*x] += dim
    h = Q(t,12)-2
    assert joint[1-h,2+h]>=1
    joint[1-h,2+h] -= 1
    joint[1-h+t,2+h] += 1
    return {m:sum(dim*a**(m-1)*b for (a,b),dim in joint.items()) for m in range(2,14)}


def det71(A,p):
    # Modular column elimination
    a = [[v.numerator*pow(v.denominator,-1,p)%p for v in row] for row in A]
    d = 1
    for i,row in enumerate(a):
        k = next(k for k in range(i,len(row)) if row[k])
        if k!=i:
            d = -d
            for r in a:
                r[i],r[k] = r[k],r[i]
        d = d*row[i]%p
        inv = pow(row[i],-1,p)
        for j in range(i+1,len(row)):
            factor = row[j]*inv%p
            if factor:
                for r in a[i:]:
                    r[j] = (r[j]-factor*r[i])%p
    return d


if __name__=="__main__":
    values = [(0,independent_values(0,{}))]
    for s in rows:
        t,levels,_ = datum(s)
        values.append((t,independent_values(t,levels)))
    A = []
    with Path(__file__).with_name('word14.csv').open() as f:
        data = csv.reader(f)
        assert next(data)[2:]==['N%02d'%i for i in range(71)]
        for words,pads,*row in data:
            w = tuple(map(int,words.split()))
            pads = tuple(map(int,pads.split()))
            assert sum(m+1 for m in w)+sum(pads)==14 and all(j>=1 for j in pads)
            target = [prod(prism[m] for m in w)*prod(196884+(3**j-1)*t for j in pads)
                      for t,prism in values]
            assert target == list(map(Q,row)),(w,pads)
            A.append(target)
    assert len(A)==71
    print('All 5041 entries agree.')
    for p in (65537,10**9+7,10**6+3):
        d = det71(A,p)
        assert d
        print('Modulus and determinant:',p,d)
