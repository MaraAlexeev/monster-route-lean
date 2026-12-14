"""Check the certificates without importing rank.py. Run with Python 3.9+."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod, comb, lcm
import csv
if not __debug__: raise RuntimeError("Enable assertions")
base=Path(__file__).parent

def direct(s):
    # Explicit multiplicities on Sym^2(ad) minus the invariant line.
    n=int(s[1:])
    if s[0]=='A':
        n+=1
        d,h=n*n-1,n
        extra=[(2,n*n*(n-1)*(n+3)//4),(-2,n*n*(n+1)*(n-3)//4),(-n,d)]
    elif s[0] in 'BD':
        n=2*n+int(s[0]=='B')
        d,h=comb(n,2),n-2
        extra=[(2,(n+2)*(n+1)*n*(n-3)//12),(-4,comb(n,4)),(4-n,comb(n+1,2)-1)]
    elif s[0]=='C':
        h=n+1
        n*=2
        d=comb(n+1,2)
        extra=[(2,comb(n+3,4)),(-h-1,comb(n,2)-1),
               (-1,comb(d+1,2)-comb(n+3,4)-comb(n,2))]
    else:
        d,h,large,e,small={'E6':(78,12,2430,-6,650),'E7':(133,18,7371,-8,1539),
            'E8':(248,30,27000,-12,3875),'F4':(52,9,1053,-5,324),
            'G2':(14,4,77,Q(-10,3),27)}[s]
        extra=[(2,large),(e,small)]
    mult={}
    for x,b in extra+[(-2*h,1),(-h,d),(0,comb(d,2)-d)]:
        mult[x]=mult.get(x,0)+b  # also merges coincidences in A1 and D4
    assert min(mult.values())>=0 and sum(mult.values())==d*d
    return d,h,mult

def values():
    out={}
    for line in (base/'currents.txt').read_text().splitlines():
        if not line.strip() or line.startswith('#'): continue
        i,d,*summands=line.split()
        i,d=int(i),int(d)
        assert i not in out
        vals={'d':Q(d),**{'p'+str(j):Q(0) for j in range(4,14)}}
        total=0
        for s in summands:
            if s=='R':
                assert i==1 and d==24
                total+=24
                continue
            root,level=s.split(':')
            k,f=map(int,(level+'*1').split('*')[:2])
            dim,h,mult=direct(root)
            assert Q(h,k)==Q(d,24)-1
            total+=dim*f
            for m in range(4,14):
                vals['p'+str(m)]+=f*sum(b*Q(x,k)**m for x,b in mult.items())
        assert total==d
        out[i]=vals
    assert sorted(out)==list(range(1,71))
    return [out[i] for i in sorted(out)]

def det(A):
    # Rational determinant by row clearing and fraction-free Bareiss elimination.
    scale=[lcm(*(x.denominator for x in row)) for row in A]
    B=[[int(x*m) for x in row] for row,m in zip(A,scale)]
    prev=sgn=1
    for i in range(len(B)-1):
        if not B[i][i]:
            k=next(k for k in range(i+1,len(B)) if B[k][i])
            B[i],B[k]=B[k],B[i]
            sgn=-sgn
        c=B[i][i]
        for j in range(i+1,len(B)):
            for k in range(i+1,len(B)):
                B[j][k],r=divmod(B[j][k]*c-B[j][i]*B[i][k],prev)
                assert r==0
        prev=c
    return Q(sgn*B[-1][-1],prod(scale))

def read(file):
    with (base/file).open() as f: return list(csv.reader(f))

def check():
    V=values()
    assert len(set(v['d'] for v in V))==29
    assert len(set(v['p7'] for v in V))==70
    assert len(set([0]+[v['p7']+v['d'] for v in V]))==71
    print("d + p7 gives 71 distinct values including the zero current space.")
    a,b,c,d=[V[i-1]['p4'] for i in [59,58,69,68]]
    control=Q(21504,480)*(a-b)-Q(13,31)**2*(c-d)
    assert control==Q(1207664640,31)
    print("Four-lattice cube:",a,b,c,d,"   signed value",control)
    def measurement(t): return [prod(v[s] for s in t) for v in V]
    def cost(t): return sum(1 if s=='d' else int(s[1:])+1 for s in t)
    head,*data=read('matrix.csv')
    assert head[2:]==['N%02d'%i for i in range(1,71)] and len(data)==70
    matrix=[]
    for name,g,*r in data:
        t=name.split('*')
        assert 1<=cost(t)==int(g)<=14 and measurement(t)==list(map(Q,r))
        matrix.append(list(map(Q,r)))
    determinant=det(matrix)
    assert determinant
    print("All 4900 entries agree. Nonzero exact rational determinant.")
    for p in [1000000007,1000000009,1000003]:
        residue=determinant.numerator*pow(determinant.denominator,-1,p)%p
        print("Unscaled determinant mod",p,"=",residue)
        assert residue
    W=read('detector.csv')[1:]
    assert [s for s,_ in W]==[r[0] for r in data]
    assert all(sum(Q(w)*x for (_,w),x in zip(W,col))==1 for col in zip(*matrix))
    print("The linear detector returns exactly 1 in each of the 70 cases.")
    Z=read('control13.csv')[1:]
    assert [int(i) for i,w in Z]==list(range(1,71))
    weights=[Q(w) for i,w in Z]
    assert sum(weights)==1
    def apply(t): return sum(w*x for w,x in zip(weights,measurement(t)))
    tests=[]
    # At most two prisms can occur below genus 15.
    for m in range(3):
        for prisms in combinations_with_replacement([s for s in V[0] if s!='d'],m):
            for j in range(14-cost(prisms)):
                t=('d',)*j+prisms
                if t: tests.append(t)
    assert len(tests)==71 and all(apply(t)==0 for t in tests)
    assert apply(('d',)*14)!=0
    print("The normalized signed control kills all 71 nonconstant tests through cost 13.")
    print("d^14 detects this control. All certificate checks passed.")

if __name__=='__main__': check()
