# SPDX-License-Identifier: Apache-2.0
"""Determine values for 18 trivalent vertices from overlaps of two 5-cycles."""
from higher_graphs import *
from check_axes import solve
# The generator comes from the earlier proof in diagram_search.py.
def generate(n, hexagon=False):
    """All simple cubic graphs up to relabeling, with duplicates.
    Number fresh vertices in order of discovery. Complete the first unfinished
    vertex, taking its remaining neighbors in increasing order. In hexagon
    mode start with a hexagon and six distinct spokes, require connectedness
    and never create cycles of length below six.
    """
    A = [set() for _ in range(n)]
    if hexagon:
        for i in range(6):
            A[i] = {(i-1)%6, (i+1)%6, i+6}
            A[i+6] = {i}

    def visit(v, seen, start):
        while v < seen and len(A[v]) == 3:
            v += 1
            start = v+1
        if v == n:
            yield frozen(A)
            return
        if v == seen:
            if hexagon:
                return
            seen += 1                # exterior may be disconnected
        bad = set(A[v])
        if hexagon:
            bad.add(v)
            for _ in range(3):
                bad.update({w for u in bad for w in A[u]})
        for w in range(max(v+1,start), min(n,seen+1)):
            if w in bad or len(A[w]) == 3:
                continue
            A[v].add(w)
            A[w].add(v)
            yield from visit(v, max(seen,w+1), w+1)
            A[v].remove(w)
            A[w].remove(v)
    yield from visit(6,12,7) if hexagon else visit(0,0,1)



class Linear:
    def __init__(self,coeff):
        self.c=coeff
    def __add__(self,other):
        if isinstance(other,Linear):
            return Linear([a+b for a,b in zip(self.c,other.c)])
        return Linear(self.c[:-1]+[self.c[-1]+other])
    __radd__=__add__
    def __mul__(self,other):return Linear([other*t for t in self.c])
    __rmul__=__mul__
    def __sub__(self,other):return self+(-1)*other
    def __rsub__(self,other):return other+(-1)*self


def basis18():
    return sorted({canon(a)[0] for a in generate(18,True)})

def calibrate18(verify=True):
    graphs=basis18()
    assert len(graphs)==5
    for j,a in enumerate(graphs):special[a]=Linear([int(i==j) for i in range(6)])
    witnesses=[]
    rows={}
    for a in graphs:
        path=next(cycles(a,6))
        ext=exterior(edges(a),path)
        for p in permutations(path):
            if p[0]!=path[0]:break
            if p[3]>p[4]:continue
            residual=overlap(ext,p)
            if isinstance(residual,Linear):
                v=list(map(Q,residual.c))
                for j,z in enumerate(v[:-1]):
                    if not v[j]:continue
                    if j in rows:v=[s-v[j]*t for s,t in zip(v,rows[j])]
                    else:
                        rows[j]=[s/v[j] for s in v]
                        witnesses.append((ext,p))
                        break
                else:assert v[-1]==0
            else:assert residual==0
            if len(rows)==5:break
        if len(rows)==5:break
    assert len(rows)==5
    ans=solve([v[:-1] for v in rows.values()],[-v[-1] for v in rows.values()])
    for a,x in zip(graphs,ans):
        assert x.denominator==1
        special[a]=int(x)
    hard.cache_clear()
    evaluate.cache_clear()
    if verify:
        for ext,p in witnesses:assert overlap(ext,p)==0
    return [special[a] for a in graphs]

if __name__=='__main__':
    print(calibrate(14),calibrate(16))
    print(calibrate18())
