"""Calculate fingerprints of simple summands by split Casimir traces."""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import csv
from math import prod
if not __debug__: raise RuntimeError('Enable assertions')

def info(name):
    n=int(name[1:])
    t=name[0]
    if t=='A':return n*(n+2),n+1,2,n+1
    if t=='B':return n*(2*n+1),2*n-1,4,2*n-3
    if t=='C':return n*(2*n+1),n+1,1,n+2
    if t=='D':return n*(2*n-1),2*n-2,4,2*n-4
    return {'E6':(78,12,6,8),'E7':(133,18,8,12),'E8':(248,30,12,20),
            'F4':(52,9,5,6),'G2':(14,4,F(10,3),F(8,3))}[name]

def parse(tag):
    a,_,m=tag.partition('*')
    n,k=a.split(':')
    return [(n,int(k))]*int(m or '1')

def load_rows():
    data={}
    for line in Path(__file__).with_name('currents.txt').read_text().splitlines():
        if not line or line.startswith('#'): continue
        i,d,*f=line.split()
        i,d=int(i),int(d)
        factors=[] if f==['R'] else sum(map(parse,f),[])
        assert i not in data
        if i!=1:
            assert sum(info(n)[0] for n,k in factors)==d,i
            assert all(24*info(n)[1]==(d-24)*k for n,k in factors),i
            assert sum(F(info(n)[0]*k,k+info(n)[1]) for n,k in factors)==24
        else: assert not factors and d==24
        data[i]=(d,factors)
    assert sorted(data)==list(range(1,71))
    return [data[i] for i in sorted(data)]

@lru_cache(None)
def spectrum(name):
    d,h,b,c=info(name)
    # Sym^2 adjoint minus the invariant line: power sums of order 0,1,2
    s=[d*(d+1)//2-1,h*d+2*h,3*h*h*d-4*h*h]
    roots=sorted(set(map(F,(2,-b,-c))))
    ans={-2*h:1,-h:d,0:d*(d-1)//2-d}
    for v in roots:
        z=[x for x in roots if x!=v]
        num=s[1]-z[0]*s[0] if len(z)==1 else s[2]-sum(z)*s[1]+prod(z)*s[0]
        m=num/prod(v-x for x in z)
        assert m>=0 and m.denominator==1,(name,m)
        ans[v]=ans.get(v,0)+int(m)
    assert sum(ans.values())==d*d
    assert sum(t*m for t,m in ans.items())==0
    assert sum(t*t*m for t,m in ans.items())==4*d*h*h
    return {v:m for v,m in ans.items() if m}


def columns():
    rows=load_rows()
    data={1:[F(d) for d,f in rows]}
    for j in range(5,15):
        data[j]=[sum((a*F(t,k)**(j-1) for n,k in factors
                      for t,a in spectrum(n).items()),F(0)) for d,factors in rows]
    return data

def tests(h,low=1):
    # Positive integers are handle costs. 1 stands for d, j >= 5 for p_(j-1).
    if h==0: yield ()
    for j in range(low,h+1):
        if j==1 or j>=5:
            for tail in tests(h-j,j):
                yield (j,)+tail

def label(t):
    return '*'.join('d' if j==1 else 'p'+str(j-1) for j in t)

def matrix():
    data=columns()
    return {t:[prod(data[j][i] for j in t) for i in range(70)]
            for h in range(1,15) for t in tests(h)}

def pivots(A):
    # Exact echelon reduction. Each row is indexed by its test.
    basis={}
    for t,v in A.items():
        z=v[:]
        for j in range(len(z)):
            c=z[j]
            if not c: continue
            if j not in basis:
                basis[j]=(t,[x/c for x in z])
                break
            z=[x-c*y for x,y in zip(z,basis[j][1])]
    return [t for t,w in basis.values()]

def solve(A,b):
    # Solve a square nonsingular system over Q, or set non-pivot variables to zero.
    M=[list(map(F,r))+[F(y)] for r,y in zip(A,b)]
    j=0
    piv=[]
    for i,r in enumerate(M):
        while all(w[j]==0 for w in M[i:]):
            j+=1
            assert j<len(r)-1
        k=next(k for k in range(i,len(M)) if M[k][j])
        M[i],M[k]=M[k],M[i]
        c=M[i][j]
        M[i]=[x/c for x in M[i]]
        piv.append(j)
        for k in range(i+1,len(M)):
            if M[k][j]:
                M[k]=[x-M[k][j]*y for x,y in zip(M[k],M[i])]
        j+=1
    x=[F(0)]*(len(M[0])-1)
    for r,j in reversed(list(zip(M,piv))):
        x[j]=r[-1]-sum(a*b for a,b in zip(r,x))
    assert all(sum(i*j for i,j in zip(row,x))==y for row,y in zip(A,b))
    return x

def write(file,rows):
    with Path(__file__).with_name(file).open('w',newline='') as f:
        csv.writer(f,lineterminator='\n').writerows(rows)

if __name__=='__main__':
    A=matrix()
    S=pivots(A)
    assert len(S)==70
    B=[A[t] for t in S]
    for h in range(1,15):
        print(h, 'tests',sum(sum(t)<=h for t in A),'rank',sum(sum(t)<=h for t in S))
    write('matrix.csv',[['test','handles']+['N%02d'%i for i in range(1,71)]]
          +[[label(t),sum(t)]+A[t] for t in S])
    weights=solve(list(zip(*B)),[1]*70)
    write('detector.csv',[['test','coefficient']]+[[label(t),c] for t,c in zip(S,weights)])
    print('detector support',sum(bool(w) for w in weights))
    T=[A[t] for t in S if sum(t)<=13]
    fake=solve([[1]*70]+T,[1]+[0]*len(T))
    assert sum(fake)==1 and all(sum(a*b for a,b in zip(fake,r))==0
                                     for t,r in A.items() if sum(t)<=13)
    print('signed control support',sum(bool(w) for w in fake))
    write('control13.csv',[['number','coefficient']]+[[i,w] for i,w in enumerate(fake,1)])
