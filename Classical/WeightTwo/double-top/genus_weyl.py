"""Rebuild the prism rank directly from Dynkin diagrams (Python 3.9+, no packages).
Run by itself, or pass the free-points folder to cross-check the files afterwards.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
import csv
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Checks need assertions enabled")

# Lie types by number from van Ekeren et al., arXiv:2005.12248, Table 2.
# Powers are multiplicities. We derive all dimensions and levels below.
rows = """
R; A1^12; D4 A2; C4; A1^16; A2^6; A3^3 A1; A5 B2 A1; A4^2; D5 A1;
A6; B2^6; D4 A2^4; F4 A2; A1^24; A3^4 A1^4; A5 D4 A1^3; A7 A1^3; D5 C3 A1^2; D6 A1^2;
C5 G2 A1; C4 A4^2; B3^4; A2^12; D4^2 B2^4; A5^2 B2 A2^2; A8 A2^2; E6 B2 A2; B4^3; A3^8;
D5^2 A3^2; E6 G2^3; A7 C3^2 A3; D7 A3 G2; C7 A3; A8 F4; A4^6; C4^4; D6 C4 B3^2; A9 A4 B3;
B6^2; D4^6; A5^4 D4; E6 C5 A5; E7 A5; A6^4; D8 B4^2; C6^2 B4; A7^2 D5^2; D9 A7;
A8^3; C8 F4^2; E7 B5 F4; D6^4; A9^2 D6; C10 B6; B12; E6^4; A11 D7 E6; A12^2;
D8^3; E8 B8; A15 D9; D10 E7^2; A17 E7; D12^2; A24; E8^3; D16 E8; D24
""".split(";")
assert len(rows) == 70


@lru_cache(None)
def adjoint_square(name):
    """Generate roots, then decompose ad ⊗ ad via signed Weyl characters."""
    t, n = name[0], int(name[1:])
    # Cij = <alpha_j, alpha_i^vee>. w_i = ell |alpha_i|²/2.
    nodes = range(n)
    weights = dict(B=[2]*(n-1)+[1], C=[1]*(n-1)+[2],
                   F=[2,2,1,1], G=[3,1]).get(t, [1]*n)
    ell = max(weights)
    C = [[2*int(i==j) for j in nodes] for i in nodes]
    for j in range(1,n):
        i = j-1
        if j == n-1 and t in 'DE':
            i = n-3 if t == 'D' else 2
        C[i][j] = -max(1, weights[j]//weights[i])
        C[j][i] = -max(1, weights[i]//weights[j])
    def dynkin(v):
        return [sum(a*b for a,b in zip(row,v)) for row in C]
    # Closure of the simple roots under simple reflections.
    todo = [tuple(int(i==j) for i in nodes) for j in nodes]
    roots = set(todo)
    for a in todo:
        for i, pairing in enumerate(dynkin(a)):
            if pairing:
                b = a[:i]+(a[i]-pairing,)+a[i+1:]
                if b not in roots:
                    roots.add(b)
                    todo.append(b)
    positive = [a for a in roots if sum(a)>0]
    theta = max(positive, key=sum)
    D = len(roots)+n
    assert 2*len(positive) == len(roots)
    # Represent mu = rho + v through simple-root coordinates v.
    def casimir(v):
        return Q(sum(a*w*(2+b) for a,w,b in zip(v,weights,dynkin(v))),ell)
    C_ad = casimir(theta)
    mult = Counter()
    for beta in list(roots)+[(0,)*n]*n:
        v = [a+b for a,b in zip(theta,beta)]
        labels = [1+x for x in dynkin(v)]
        sign = 1
        while 0 not in labels:
            m = min(labels)
            if m>0:
                mult[tuple(v)] += sign
                break
            i = labels.index(m)
            v[i] -= m
            labels = [x-m*row[i] for x,row in zip(labels,C)]
            sign = -sign
    # Weyl dimension formula.
    proots = [tuple(a*w for a,w in zip(root,weights)) for root in positive]
    denominator = prod(sum(root) for root in proots)
    split = Counter()
    for v,copies in mult.items():
        assert copies>=0
        if copies:
            labels = [1+x for x in dynkin(v)]
            numerator = prod(sum(a*b for a,b in zip(root,labels)) for root in proots)
            dim,rem = divmod(numerator,denominator)
            assert rem==0 and dim>0
            split[casimir(v)/2-C_ad] += copies*dim
    assert sum(split.values()) == D**2 and split[-C_ad] == 1
    assert sum(x*y for x,y in split.items()) == 0
    assert sum(x*x*y for x,y in split.items()) == D*C_ad**2
    return D,C_ad/2,split


def datum(row):
    if row.strip() == 'R':
        return 24,Counter(),[Q(0)]*10
    factors = Counter()
    for label in row.split():
        root,_,copies = label.partition('^')
        factors[root] += int(copies or 1)
    d = sum(adjoint_square(r)[0]*c for r,c in factors.items())
    levels = Counter()
    moments = [Q(0)]*10
    for root,c in factors.items():
        _,h,spec = adjoint_square(root)
        k = 24*h/(d-24)
        assert k>0 and k.denominator==1
        levels[root,int(k)] = c
        for x,dim in spec.items():
            for m in range(4,14):
                moments[m-4] += c*dim*(x/k)**m
    return d,levels,moments


def rank(A,p):
    """Return rank and signed pivot product (determinant if square, full rank)."""
    B = [[x.numerator*pow(x.denominator,-1,p)%p for x in row] for row in A]
    i,det = 0,1
    for col in range(len(A[0])):
        j = next((j for j in range(i,len(A)) if B[j][col]),None)
        if j is None:
            continue
        if i!=j:
            B[i],B[j] = B[j],B[i]
            det = -det
        det = det*B[i][col]%p
        a = pow(B[i][col],-1,p)
        for j in range(i+1,len(A)):
            if B[j][col]:
                factor = B[j][col]*a%p
                B[j] = [(x-factor*y)%p for x,y in zip(B[j],B[i])]
        i += 1
    return i,det


def rational_profile(measurements,costs):
    """Exactly reduce integer representatives by primitive, fraction-free rows."""
    from math import gcd,lcm
    basis = {}
    for t in sorted(measurements,key=costs.get):
        v = measurements[t]
        scale = lcm(*(x.denominator for x in v))
        row = [int(x*scale) for x in v]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                basis[j] = (row,costs[t])
                break
            other,_ = basis[j]
            row = [other[j]*x-row[j]*y for x,y in zip(row,other)]
            div = gcd(*row)
            if not div:
                break
            row = [x//div for x in row]
    return [sum(h<=i for _,h in basis.values()) for i in range(1,15)]


def calculate():
    data = [datum(r) for r in rows]
    seq = [('d',1)]+[('p'+str(m),m+1) for m in range(4,14)]
    basis = {name:[row[i] for row in ([d]+mom for d,_,mom in data)]
             for i,(name,_) in enumerate(seq)}
    assert len(set(basis['p7'])) == 70
    assert len({0}|{a+b for a,b in zip(basis['d'],basis['p7'])}) == 71
    print(adjoint_square.cache_info().currsize,'simple types. d+p7 separates all 71.')
    cube = [basis['p4'][i-1] for i in (59,58,69,68)]
    a,b,c,d = cube
    print('Cube:',*cube,'signed:',Q(21504,480)*(a-b) - Q(13,31)**2*(c-d))
    measurements,costs = {},{}
    for prisms in range(3):
        for terms in combinations_with_replacement(seq[1:],prisms):
            j = sum(cost for _,cost in terms)
            for i in range(0,15-j):
                if i+j==0:
                    continue
                variables = ['d']*i+[t for t,_ in terms]
                label = '*'.join(variables)
                costs[label] = i+j
                measurements[label] = [prod(basis[t][u] for t in variables) for u in range(70)]
    exact = rational_profile(measurements,costs)
    print('Ranks over Q',*exact)
    for p in (65537,1_000_000_007):
        ranks = [rank([v for t,v in measurements.items() if costs[t]<=i],p)[0]
                 for i in range(1,15)]
        print('Ranks modulo',p,*ranks)
        assert ranks[-1]==70 and ranks==exact
    return data,measurements,costs


def compare(path,data,measurements,costs):
    found = set()
    for line in (path/'currents.txt').read_text().splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        idx,d,*items = line.split()
        i = int(idx)
        current = Counter()
        for item in items:
            if item != 'R':
                tag,_,copies = item.partition('*')
                root,level = tag.split(':')
                current[root,int(level)] += int(copies or 1)
        assert (int(d),current) == data[i-1][:2],i
        found.add(i)
    assert found == set(range(1,71))
    print('All 70 labels, dimensions, types, multiplicities and levels agree.')
    def csvdata(name):
        with (path/name).open() as f:
            return list(csv.reader(f))[1:]
    selected = []
    for label,cost,*row in csvdata('matrix.csv'):
        assert int(cost)==costs[label] and list(map(Q,row))==measurements[label]
        selected.append(measurements[label])
    assert len(selected)==70
    for p in (65537,1_000_000_007):
        print('Selected rank, determinant modulo',p,rank(selected,p))
    weights = {name:Q(x) for name,x in csvdata('detector.csv')}
    assert all(sum(w*measurements[name][i] for name,w in weights.items())==1
               for i in range(70))
    signed = [Q(x) for _,x in csvdata('control13.csv')]
    assert len(signed)==70 and sum(signed)==1
    support = [t for t,row in measurements.items() if sum(x*w for x,w in zip(row,signed))]
    assert min(costs[t] for t in support)==14 and '*'.join(['d']*14) in support
    print('4900 entries, detector and signed control verified exactly.')


if __name__ == "__main__":
    results = calculate()
    if len(sys.argv)>1:
        compare(Path(sys.argv[1]),*results)
