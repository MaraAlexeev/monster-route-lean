# SPDX-License-Identifier: Apache-2.0
from fractions import Fraction as F
from functools import lru_cache
def add(*dicts):
    vals={}
    for d in dicts:
        for k,v in d.items(): vals[k]=vals.get(k,F(0))+v
    return {k:v for k,v in vals.items() if v}
def scale(d,c):
    return {k:v*c for k,v in d.items() if v*c}
def sumlin(d,func):
    return add(*(scale(func(k),v) for k,v in d.items()))
@lru_cache(None)
def vir(n,s,h=0):
    if not s:
        if n==0:return {s:F(h)}
        if n<(-1 if h==0 else 0):return {(-n,):F(1)}
        return {}
    k=s[0]; r=s[1:]
    if n<=-k:return {(-n,)+s:F(1)}
    return add(sumlin(vir(n,r,h),lambda w:vir(-k,w,h)),scale(vir(n-k,r,h),n+k),{r:F(2*(n**3-n)) if n==k else F(0)})
def reduce_basis(cols):
    basis={}
    for i,col in enumerate(cols):
        c=col.copy();d={i:F(1)}
        while c:
            k=min(c)
            if k not in basis:
                basis[k]=(scale(c,1/c[k]),scale(d,1/c[k]))
                break
            a,b=basis[k];d=add(d,scale(b,-c[k]));c=add(c,scale(a,-c[k]))
        if not c:yield i,d
Sbasis=[(6,),(4,2),(3,3),(2,2,2)]
N=196884
V4={(4,):F(8319),(2,2):F(2542)}
def toproj(s):
    return {(i,t):v for i in [2,3,4,6] for t,v in vir(i,s).items()}
p0={(2,(4,)):6*F(8319)+1,(2,(2,2)):6*F(2542),(3,(3,)):F(7*N,12),(4,(2,)):F(8*N,6)+10,(6,()):F(10*N)}
d=next(reduce_basis([toproj(s) for s in Sbasis]+[p0]))[1]
V6={s:-d[i] for i,s in enumerate(Sbasis)}
print('V6',V6)
def symm(h,l,r,odd=True):
    return add({(h,l,r):F(1)},{(h,r,l):F(-1 if odd else 1)})
def op(n,col,odd=False):
    out=[]
    for (h,l,r),c in col.items():
        out.append({(h,w,r):v*c for w,v in vir(n,l,h).items()})
        out.append({(h,l,w):v*c*(-1 if odd else 1) for w,v in vir(n,r,h).items()})
    return add(*out)
def many(ns,col,odd=False):
    for n in reversed(ns):col=op(n,col,odd)
    return col
A=symm(0,(2,),())
C=add({(2,(),()):F(1)},{(0,(2,),(2,)):F(1,12)})
def V6sing():
    p=add(*(scale(symm(0,s,(),False),c) for s,c in V6.items()))
    q=add(*(scale(symm(0,s,(2,),False),c/6) for s,c in V4.items()))
    z=add(scale(symm(2,(2,),(),False),620),scale(symm(2,(1,1),(),False),507))
    return add(p,q,z)
M=V6sing()
cols=[many(t,A) for t in [(-4,),(-3,-1),(-2,-2),(-2,-1,-1),(-1,)*4]]
cols.extend([op(-2,C,True),op(-1,op(-1,C,True)),op(0,M,True)])
result=many([-2,-2],A,True)
print('all',len(set(k for x in cols for k in x))//2)
print('dependencies',list(reduce_basis(cols+[result])))
assert list(reduce_basis(cols+[result]))==[(7,{7:1,0:-2604,1:-3813,2:-744,3:-2604,4:-439,5:-1240,6:-1014})]
