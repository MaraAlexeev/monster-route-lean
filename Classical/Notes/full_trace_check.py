"""Independent verification in the full 196884-dimensional space.
Each term is a product of indexed factors f, h, w (omega), x (test vector)
or d (Kronecker delta). Every repeated index is summed. No numerical VOA data.
"""
from itertools import permutations, count
from collections import Counter
from fractions import Fraction as Q

new=count(100).__next__
def wheel(t):
    """Right hand side of Matsuo 4.1, omitting alternation at length five."""
    w=lambda a: ('w',a)
    f=lambda *a: ('f',*a)
    d=lambda *a: ('d',*a)
    n=len(t)
    if n==1:
        yield 32814,[w(*t)]
    if n==2:
        yield 4620,[d(*t)]
        yield 5084,list(map(w,t))
    if n==3:
        yield 900,[f(*t)]
        yield 744,list(map(w,t))
        for i in range(3):
            a,b,c=t[i:]+t[:i]
            yield 620,[d(a,b),w(c)]
    if n==4:
        a,b,c,e=t
        for k,(u,v,y,z) in [(166,(a,b,c,e)),(-116,(a,c,b,e)),(166,(a,e,b,c))]:
            j=new()
            yield k,[f(u,v,j),f(y,z,j)]
            yield 52,[d(u,v),d(y,z)]
        yield 104,list(map(w,t))
        for i in range(4):
            a,b,c,e=t[i:]+t[:i]
            yield 114,[f(a,b,c),w(e)]
        for i in range(4):
            for j in range(i):
                yield 80,[d(t[i],t[j])]+[w(t[h]) for h in range(4) if h not in (i,j)]
    if n==5:
        yield 14,list(map(w,t))
        for i in range(5):
            a,b,c,e,g=t[i:]+t[:i]
            for k,(u,v,y,z) in [(30,(a,b,e,g)),(4,(a,e,b,g)),(-22,(a,g,b,e))]:
                j,l=new(),new()
                yield k,[f(u,v,j),f(j,c,l),f(y,z,l)]
            for k,(u,v,y,z) in [(20,(a,b,c,e)),(-14,(a,c,b,e)),(20,(a,e,b,c))]:
                j=new()
                yield k,[f(u,v,j),f(y,z,j),w(g)]
                yield 6,[d(u,v),d(y,z),w(g)]
            for u,v,y,z,p in [(a,b,c,e,g),(a,c,b,e,g)]:
                yield 8,[d(u,v),f(y,z,p)]
                yield 14,[w(u),w(v),f(y,z,p)]
                yield 10,[d(u,v),w(y),w(z),w(p)]

def diff(L):
    for i,b in enumerate(L):
        if b[0]=='f':yield L[:i]+[('h',*b[1:])]+L[i+1:]

def port(L,S): # index list on cut and factors outside
    t=[]
    for i,j in enumerate(S):
        a=set(L[j][1:])
        for k in (S[i-1],S[(i+1)%len(S)]):a-=set(L[k][1:])
        assert len(a)==1
        t.extend(a)
    return t,[v for i,v in enumerate(L) if i not in S]

def reduced(L,c,out):
    # Contract metric wires first. Allow a closed wire.
    for i,v in enumerate(L):
        if v[0]=='d':
            _,a,b=v
            R=[(u[0],*(a if j==b else j for j in u[1:])) for u in L[:i]+L[i+1:]]
            return reduced(R,c*(196884 if a==b else 1),out)
    for i,v in enumerate(L):
        if v[0]=='w':
            for j,u in enumerate(L):
                if j==i or v[1] not in u[1:]:continue
                if u[0]=='h':return
                if u[0]=='x':return # take the free test vector perpendicular to omega
                R=[r for k,r in enumerate(L) if k not in (i,j)]
                if u[0]=='w':return reduced(R,12*c,out)
                p=list(u[1:]);p.remove(v[1])
                return reduced(R+[('d',*p)],2*c,out)
    I=[i for i,v in enumerate(L) if v[0]=='f']
    h=next(i for i,v in enumerate(L) if v[0]=='h')
    if len(set(L[h]))<4:return
    if any(len(set(L[i][1:])&set(L[h][1:]))>=2 for i in I):return
    for i in I:
        a,b,e=L[i][1:]
        if len({a,b,e})<3:
            rem=a^b^e
            return reduced(L[:i]+L[i+1:]+[('w',rem)],32814*c,out)
    for n in (2,3,4):
        for S in permutations(I,n):
            if all(len(set(L[S[k]][1:])&set(L[S[k-1]][1:]))>=(2 if n==2 else 1) for k in range(n)):
                if n==2:
                    a,b=(L[j][1:] for j in S)
                    p=set(a)&set(b)
                    if len(p)==3:
                        R=[r for k,r in enumerate(L) if k not in S]
                        return reduced(R,c*(4620*196884+5084*12),out)
                t,R=port(L,S)
                for m,U in wheel(t):reduced(R+U,c*m,out)
                return
    def name(P):
        D={}
        for i,j in enumerate(P):
            for k in L[j][1:]:D.setdefault(k,[]).append(str(i))
        return ' '.join(sorted(''.join(z) for z in D.values() if len(z)==2)) or 'H'
    assert not any(u[0]=='w' for u in L)
    key=min(name((h,)+p) for p in permutations(I))
    out[key]+=c

def trial(s,cycle):
    S=list(map(int,cycle))
    V=[[] for _ in range(1+max(int(i) for i in s if i.isdigit()))]
    X=[]
    for pair in s.split():
        j=new()
        for i in pair:V[int(i)].append(j)
    for v in V:
        for _ in range(3-len(v)):
            j=new();v.append(j);X.append(('x',j))
    L=[('f',*v) for v in V]+X
    t,R=port(L,S)
    out=Counter()
    for swap in range(1+(len(S)==5)):
        if swap:t[0],t[1]=t[1],t[0]
        edges=[new() for _ in S]
        left=[('f',edges[i-1],edges[i],j) for i,j in enumerate(t)]
        for l in diff(left):reduced(l+R,1,out)
        for m,U in wheel(t):
            for u in diff(U):reduced(u+R,-m,out)
    return {k:v for k,v in out.items() if v}

cases=[('01 02 12','012'),('01 02 12 14 24 34','012'),
       ('01 02 12 13 24 34','012'),('01 02 13 14 23 24','0132'),
       ('01 02 03 14 25 26 35 36 46','0253'),
       ('01 02 14 25 26 35 36 45 46','01452')]
if __name__=='__main__':
    pivots={}
    for args in cases:
        row=trial(*args)
        print(row)
        while row:
            k=max(row,key=lambda s:(len(s),s!='H',s))
            if k not in pivots:
                print('pivot',k,row[k])
                pivots[k]={j:Q(v,row[k]) for j,v in row.items()}
                break
            a=row[k]
            for j,v in pivots[k].items():row[j]=row.get(j,0)-a*v
            row={j:v for j,v in row.items() if v}
    assert pivots['H']=={'H':1}
    assert k=='H' and row[k]==137417280==2**6*3*5*7*11**2*13**2
    assert 4620==2**2*3*5*7*11 and 4056==2**3*3*13**2
    print("Full-space rigidity coefficient and exceptional prime factors checked.")

# Check every stress-dependent coefficient without relying on its printing.
# Inserting omega in the first slot must give twice the preceding trace.
def stress_expansion(n):
    from itertools import permutations
    def terms(k,E):
        # E is a list of cubic, metric and stress factors. External slots
        # are 0,...,n-2. Slot n-1 is fed the stress vector.
        for i,v in enumerate(E):
            if v[0]=='d':
                _,a,b=v
                if a<n-1 and b<n-1:continue
                if a<n-1:a,b=b,a
                R=[(u[0],*(b if j==a else j for j in u[1:])) for u in E[:i]+E[i+1:]]
                assert a!=b
                return terms(k,R)
        for i,v in enumerate(E):
            if v[0]!='w' or v[1]<n-1:continue
            for j,u in enumerate(E):
                if j==i or v[1] not in u[1:]:continue
                R=[r for l,r in enumerate(E) if l not in (i,j)]
                if u[0]=='w':return terms(12*k,R)
                assert u[0]=='f'
                return terms(2*k,R+[('d',*(a for a in u[1:] if a!=v[1]))])
        ids=sorted({j for u in E for j in u[1:] if j>=n-1})
        def key(order):
            names=dict(zip(ids,order))
            return tuple(sorted((u[0],*sorted(names.get(j,j) for j in u[1:])) for u in E))
        out[min(key(o) for o in permutations(range(n,n+len(ids))))]+=k
    for slot in range(n):
        out=Counter()
        t=list(range(n-1));t.insert(slot,n-1)
        for k,E in wheel(t):terms(k,E+[('w',n-1)])
        for k,E in wheel(list(range(n-1))):terms(-2*k,E)
        assert not any(out.values()),(n,slot,out)

if __name__=='__main__':
    assert 32814*12==2*196884
    for n in range(2,6):stress_expansion(n)
    print("All insertions of the stress vector reduce to twice the preceding trace.")
