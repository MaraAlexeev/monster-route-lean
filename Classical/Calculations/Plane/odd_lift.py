# SPDX-License-Identifier: Apache-2.0
"""Verify an odd plane duality using only induced cycles and small permutations."""
from itertools import combinations
C='P7 L6 P8 L5 P9 L4 P5 L11 P2 L12 P1 L2'.split()
D='P0 L3 P6 L10'.split()
E=[t+str(i) for t in 'PL' for i in range(13)]
F=[t for t in E if t not in C+D]
def adj(x,y):return x[0]!=y[0] and (int(x[1:])+int(y[1:]))%13 in (0,1,3,9)
def nbr(x,L):return [y for y in L if adj(x,y)]
def cycle(T):
 if not all(len(nbr(x,T))==2 for x in T):return False
 p=[T[0]]
 while choices:=[y for y in nbr(p[-1],T) if y not in p]:p.append(choices[0])
 return p if len(p)==12 else False
p=[10,12,11,9,1,4,3,2,6,5,7,8,0]
l=[4,3,1,6,9,8,7,11,10,12,0,5,2]
def tau(x):return ('L'+str(p[int(x[1:])])) if x[0]=='P' else ('P'+str(l[int(x[1:])]))

def perm(path,word,n):
 a=list(range(n))
 for x in word:
    if x in path:
       j=path.index(x)
       a=[(j+1)%n if i==j else j if i==(j+1)%n else i for i in a]
 return a

def stabilizes(x,path,word,n):
 p=perm(path,word,n)
 for i in range(n):
    block={i}
    for _ in range(n):
        for j,t in enumerate(path):
            if adj(t,x):continue
            pair={j,(j+1)%n}
            if block & pair:block|=pair
    if p[i] not in block:return False
 return True

g=C[:11]+sum([D[:i] for i in range(4,0,-1)],[])
assert len(g)==21
assert cycle(C)
assert all(not nbr(x,D) for x in C)
assert all(adj(x,y)==(abs(i-j)==1) for i,x in enumerate(D) for j,y in enumerate(D))
assert len(set(map(tau,E)))==26 and all(adj(x,y)==adj(tau(x),tau(y)) for x in E for y in E)
for path,n in [(C,12),(D,5)]:
 for x in path:
    assert perm(path,g[::-1]+[x]+g,n)==perm(path,[tau(x)],n)
G=[x for x in F if len(nbr(x,C))==3]
for x in F:
    if x in G: continue
    q=next(q for T in combinations(C+D,10) if (q:=cycle([x,tau(x),*T])))
    j=q.index(tau(x))
    h=q[1:j]+q[j+1:][::-1]
    assert perm(q,h[::-1]+[x]+h,12)==perm(q,[tau(x)],12)
    assert stabilizes(x,C,h+g[::-1],12) and stabilizes(x,D,h+g[::-1],5)
    print('Transfer',x,'to',tau(x),'using',' '.join(q))
for x in G:
    q=next(q for T in combinations([e for e in E if e not in G],11) if (q:=cycle([x,*T])))
    print('Complete',' '.join(q))
print('Odd duality on all 26 nodes passed.')

# Find words implementing the canonical polarity and the Singer shift.
def compose(a,b):return tuple(b[E.index(x)] for x in a)
def shift(x):
    return x[0]+str((int(x[1:])+(1 if x[0]=='L' else -1))%13)
def dual(x):return ('L' if x[0]=='P' else 'P')+x[1:]
def shifted(j,x):
    for _ in range(j%13):x=shift(x)
    return x
def translated(j,x):return shifted(j,tau(shifted(-j,x)))
gens=[tuple(translated(j,x) for x in E) for j in range(13)]
target=[tuple(map(fn,E)) for fn in (shift,dual)]
seen={tuple(E):()}
queue=[tuple(E)]
for a in queue:
    for j,b in enumerate(gens):
        ab=compose(a,b)
        if ab not in seen:
            seen[ab]=seen[a]+(j,)
            queue.append(ab)
    if all(t in seen for t in target):break
for name,t in zip(['Singer','polarity'],target):
    print(name,seen[t])
