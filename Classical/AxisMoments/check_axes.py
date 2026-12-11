# SPDX-License-Identifier: Apache-2.0
"""Exact tests on the known compact Moonshine algebra. Standard Python 3.8+.
Input data and conventions are in the accompanying note. No enumeration of axes.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, factorial
import sys

# p, r and suborbit size. The first row is the diagonal.
ROWS = [
    (256,256,1), (32,256,27143910000), (0,256,11707448673375),
    (13,13,2031941058560000), (4,4,91569524834304000),
    (8,0,1102935324621312000), (4,32,1254793905192960000),
    (6,6,30434513446055706624), (5,13,64353605265653760000)
]
N = sum(row[2] for row in ROWS)
D = 196883
n, b = Q(47,192), Q(23,12)
A, B = Q(13858,3), 899
a4, b4, m4, n4 = Q(496,3), -116, Q(965,9), Q(40,3)


def selector(p, r):
    return Q(p * (p-4) * (13*(p-8)*(p*p+12*p-192) - (43*p+106)*r),
             14046068736000)


def norm2(k):
    return sum(m*(Q(p,1024)-Q(1,192))**k for p, _, m in ROWS)/N


# A diagram is a list of metric factors (two labels) and symmetric cubic
# factors (three labels). On a closed graph each label occurs exactly twice.
def contract(factors):
    scale = 1
    parts = factors[:]
    while True:
        metric = next((v for v in parts if len(v) == 2), None)
        if metric is None:
            break
        parts.remove(metric)
        x, y = metric
        if x == y:
            scale *= D
        else:
            parts = [tuple(x if t == y else t for t in row) for row in parts]
    if not parts:
        return scale
    if any(len(set(v)) < 3 for v in parts):
        return 0  # trace of a slice
    sets = list(map(set,parts))
    for i,j in combinations(range(len(parts)),2):
        common = sets[i] & sets[j]
        if len(common) >= 2:
            rest = [row for k,row in enumerate(parts) if k not in (i,j)]
            if len(common) == 3:
                return scale*A*D*contract(rest)
            return scale*A*contract(rest + [tuple(sets[i] ^ sets[j])])
    # A simple cubic graph with at most twelve vertices has girth at most five.
    for length in (3,4):
        for group in combinations(range(len(parts)),length):
            for tail in permutations(group[1:]):
                cycle = (group[0],) + tail
                if not all(sets[v] & sets[cycle[t-1]] for t,v in enumerate(cycle)):
                    continue
                legs = []
                for t,v in enumerate(cycle):
                    leg, = sets[v] - sets[cycle[t-1]] - sets[cycle[(t+1)%length]]
                    legs.append(leg)
                rest = [row for k,row in enumerate(parts) if k not in group]
                if length == 3:
                    return scale*B*contract(rest+[tuple(legs)])
                new = 1 + max(max(v) for v in parts)
                w,x,y,z = legs
                total = 0
                for l,r,c,h in [((w,x),(y,z),a4,m4), ((w,z),(x,y),a4,m4),
                                ((w,y),(x,z),b4,n4)]:
                    total += c*contract(rest+[l+(new,),r+(new,)])
                    total += h*contract(rest+[l,r])
                return scale*total
    # Find an induced pentagon and two spokes adjacent outside it. In girth
    # five such spokes are nonconsecutive around the pentagon. One swap makes
    # them consecutive, introducing a 4-cycle in the swapped graph.
    for group in combinations(range(len(parts)),5):
        if any(sum(bool(sets[i] & sets[j]) for j in group if j!=i)!=2 for i in group):
            continue
        for tail in permutations(group[1:]):
            cycle = (group[0],)+tail
            if all(sets[v] & sets[cycle[t-1]] for t,v in enumerate(cycle)):
                break
        rest = [row for k,row in enumerate(parts) if k not in group]
        legs = [next(iter(sets[v]-sets[cycle[t-1]]-sets[cycle[(t+1)%5]]))
                for t,v in enumerate(cycle)]
        outside = [next(set(row) for row in rest if x in row) for x in legs]
        for t in range(5):
            if not outside[t] & outside[(t+2)%5]:
                continue
            u,v = (t+1)%5, (t+2)%5
            newlegs = legs[:]
            newlegs[u],newlegs[v] = legs[v],legs[u]
            wires = [next(iter(sets[cycle[i]] & sets[cycle[i-1]])) for i in range(5)]
            swapped = [(wires[i],wires[(i+1)%5],newlegs[i]) for i in range(5)]
            edge = max(max(row) for row in parts)+1
            return scale * (pentagon(rest, legs, edge) + pentagon(rest, newlegs, edge)
                    - contract(rest+swapped))
    raise ValueError("No supported cycle in this graph")


def pentagon(rest, legs, p):
    # The nonalternating part of the fifth trace, cyclically summed.
    q = p+1
    total = 0
    for i in range(5):
        a,b,c,d,e = legs[i:]+legs[:i]
        total += Q(89,3)*contract(rest+[(a,b,p),(p,c,q),(q,d,e)])
        total += 4*contract(rest+[(a,d,p),(p,c,q),(q,b,e)])
        total -= 22*contract(rest+[(a,e,p),(p,c,q),(q,b,d)])
        total += Q(185,9)*contract(rest+[(a,b),(c,d,e)])
        total += Q(10,3)*contract(rest+[(a,c),(b,d,e)])
    return total


def gram(k, left, right):
    # Average over all matchings of leaves. Fresh internal edge labels.
    total = 0
    for perm in permutations(range(k)):
        other = [tuple(perm[i] if i < k else i+100 for i in row) for row in right]
        total += contract(left+other)
    return Q(total,factorial(k))


def solve(matrix, rhs):
    rows = [list(map(Q,row))+[Q(v)] for row,v in zip(matrix,rhs)]
    for j in range(len(rows)):
        pivot = next(i for i in range(j,len(rows)) if rows[i][j])
        rows[j],rows[pivot] = rows[pivot],rows[j]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [v-row[j]*w for v,w in zip(row,rows[j])]
    return [row[-1] for row in rows]


# One representative per unlabeled forest. Leaves are 0,...,k-1.
forests = {
    2: [[(0,1)]],
    3: [[(0,1,2)]],
    4: [[(0,1),(2,3)], [(0,1,4),(4,2,3)]],
    5: [[(0,1),(2,3,4)], [(0,1,5),(5,2,6),(6,3,4)]],
    6: [[(0,1),(2,3),(4,5)], [(0,1),(2,3,6),(6,4,5)], [(0,1,2),(3,4,5)],
        [(0,1,6),(6,2,7),(7,3,8),(8,4,5)], [(0,1,6),(2,3,7),(4,5,8),(6,7,8)]]
}


def project(k, diagrams, extra=()):
    G = [[gram(k,l,r) for r in diagrams] for l in diagrams]
    assert G == [list(v) for v in zip(*G)]
    # A tree on t leaves evaluated on an axis has value n*b**(t-2).
    vertices = [sum(len(row)==3 for row in f) for f in diagrams]
    u = [n**((k-v)//2)*b**v for v in vertices[:len(diagrams)-len(extra)]]+list(extra)
    c = solve(G,u)
    residual = norm2(k) - sum(v*w for v,w in zip(c,u))
    print("Degree",k,"coefficients",*[str(z) for z in c])
    print("Squared residual",residual,"relative",float(residual/norm2(k)))
    assert residual >= 0
    return c, residual


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Axes", N, "degree-four dimension upper bound",comb(D+4,4))
    assert comb(D+4,4) < N
    assert all(selector(p,r)==(i==0) for i,(p,r,_) in enumerate(ROWS))
    print("Selector passed all nine pair types")
    for k, diagrams in forests.items():
        coef, loss = project(k,diagrams)
        if k <= 5:
            assert loss == 0
        else:
            assert loss == Q(20893043122659,40358415600486612684781391970304)
    ring = [(i,6+i,6+(i+1)%6) for i in range(6)]
    tr6 = b**6 + 96255*Q(-1,24)**6 + 4371*Q(11,24)**6 + 96256*Q(1,48)**6
    diagrams = forests[6]+[ring]
    result = project(6,diagrams,(tr6,))
    assert result[1] == 0 and result[0][-1] == Q(2221,83920135972381419110400)
    if "--cross-check" in sys.argv:
        # A disconnected circle has dimension D even beside a pentagon.
        petersen = ([(i,(i+1)%5,10+i) for i in range(5)] +
                    [(5+i,5+(i+2)%5,10+i) for i in range(5)])
        assert contract(petersen+[(20,20)]) == D * contract(petersen)
        # Change the cycle selection order and check the independent trace input.
        scrambled = [[tuple(reversed(row)) for row in reversed(f)] for f in diagrams]
        assert project(6,scrambled,(tr6,)) == result
        assert (b**4 + 96255*Q(-1,24)**4 + 4371*Q(11,24)**4
                + 96256*Q(1,48)**4 == Q(644,3)*b*b*n + Q(2050,9)*n*n)
        print("Reordered graph contractions and fourth power trace passed.")
