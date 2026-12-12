# SPDX-License-Identifier: Apache-2.0
"""Exact six-slot calculation for CancellationAudit.md. Uses CTblLib 1.3.11 ctomonst.tbl in the current directory."""
from fractions import Fraction as Q
from itertools import permutations
from higher_graphs import close, calibrate
# Slots 0,1,2 are inputs and 3,4,5 are outputs.
def diagrams():
    for name,edges in [
        ("T",[(0,j) for j in [-1,-2,-3]]+[(1,j) for j in [-4,-5,-6]]),
        ("I",[(-1,-2),(-3,-4),(-5,-6)]),
        ("K",[(-1,0),(-2,0),(0,1),(1,-3),(1,-4),(-5,-6)]),
        ("Y",[(j,3) for j in range(3)]+[(-j-1,j//2) for j in range(6)]),
        ("H",[(j,j+1) for j in range(3)]+[(-j-1,v) for j,v in enumerate([0,0,1,3,3,2])]),
        ("C",[(j,(j+1)%6) for j in range(6)]+[(-j-1,j) for j in range(6)])]:
        cuts={"T":["012","013"],"I":["012","024"],"K":["012","014","024","045"],
            "Y":["012","024"],"H":["012","013","015","023","025"],"C":["012"]}[name]
        for cut in cuts:
            order=list(map(int,cut))
            order += [i for i in range(6) if i not in order]
            def rename(i):
                return i if i>=0 else -order.index(-1-i)-1
            yield [(rename(i),rename(j)) for i,j in edges]

def solve(M):
    rows=[[Q(t) for t in r] for r in M]
    pivots=[]
    for i in range(len(rows[0])):
        j=len(pivots)
        r=next((k for k in range(j,len(rows)) if rows[k][i]),None)
        if r is None:continue
        rows[r],rows[j]=rows[j],rows[r]
        rows[j]=[v/rows[j][i] for v in rows[j]]
        for k in range(len(rows)):
            if k!=j:
                rows[k]=[u-rows[k][i]*v for u,v in zip(rows[k],rows[j])]
        pivots.append(i)
    for t in set(range(len(rows[0])))-set(pivots):
        x=[Q(i==t) for i in range(len(rows[0]))]
        for j,i in enumerate(pivots):x[i]=-rows[j][t]
        yield x

def matrix():
    basis=list(diagrams())
    def attach(g,order,off=0):
        def get(i):
            return off+i if i>=0 else order[-1-i]
        return [(get(i),get(j)) for i,j in g]
    slots=list(range(40,46))
    G=[];K=[];trace=[]
    for g in basis:
        left=attach(g,slots)
        trace.append(Q(sum(close(attach(g,slots[:3]+list(p))) for p in permutations(slots[:3])),6))
        gk=[0]*16;kk=[0]*16
        for x in permutations(slots[:3]):
            for y in permutations(slots[3:]):
                for i,h in enumerate(basis):
                    gk[i]+=close(left+attach(h,x+y,10))
                    for j in range(3):
                        lefts=[r for r in slots[3:] if r!=y[j]]
                        changed=list(y)
                        for r in range(2):changed[y.index(lefts[r])]=50+r
                        extra=[(20,21),(20,lefts[0]),(21,lefts[1]),(20,50),(21,51)]
                        kk[i]+=close(left+attach(h,x+tuple(changed),10)+extra)
                        extra=[(20,21),(20,lefts[0]),(20,lefts[1]),(21,50),(21,51)]
                        kk[i]-=Q(2697-155,13858)*close(left+attach(h,x+tuple(changed),10)+extra)
        G.append([Q(v,36) for v in gk]);K.append([Q(v,108) for v in kk])
    return G,K,trace


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    from molien import sym
    from local_support import U, chars, average, row_of_degree
    calibrate(14)
    G,K,tr=matrix()
    assert not list(solve(G))
    assert K==[list(r) for r in zip(*K)]
    print("Six-slot basis rank 16")
    for eigen,d,coeff in [(41,125510727015275,Q(1,1988064)),
                          (119,293553734298,Q(-1,4068792)),
                          (73,36173193327999,Q(-1,3891600)),
                          (-7,1109944460516150,Q(-1,5715360))]:
        v,=solve([[x-eigen*y for x,y in zip(a,b)] for a,b in zip(K,G)])
        t=sum(x*y for x,y in zip(tr,v))
        n=sum(x*y*g for x,r in zip(v,G) for y,g in zip(v,r))
        assert t*t/n==d and v[-1]*t/n==coeff
        chi=row_of_degree(d)
        assert average(chi,chi)==1 and average(chi,sym[3])==1
        def action(i):
            return sum(x*y for x,y in zip(v,G[i]))/t
        assert action(3)==1 and action(6)==eigen
        # The remaining terms have a same-color cherry or metric, hence vanish.
        w=-102*action(13)+66*action(9)-222*action(6)-252
        assert average(chi,sym[2])==0 and average(chi,sym[1])==0
        print(eigen,d,coeff,w,average(chi,chars[U],sym[2]))
        if eigen==41:assert w==6912
        if eigen==119:assert average(chi,chars[U],sym[2])==0
        if eigen in (73,-7):assert w==0
    assert [average(chars[U],r) for r in sym[:6]]==[0,0,0,0,1,5]
    print("U multiplicity in symmetric fifth power 5")
    pair=[average(chars[U],row_of_degree(d),sym[3])
          for d in (1,196883,842609326,18538750076)]
    assert pair==[0,1,4,10]
    print("Pair multiplicities",*pair)

if __name__=="__main__":
    main()
