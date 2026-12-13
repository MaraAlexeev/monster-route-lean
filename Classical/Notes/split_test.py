# SPDX-License-Identifier: Apache-2.0
from functools import lru_cache
from math import comb
P=1000000007
def parts(n,m=1):
 if not n:yield ()
 else:
  for i in range(m,n+1):
   for x in parts(n-i,i):yield x+(i,)
def add(*dicts):
 vals={}
 for d in dicts:
  for k,v in d.items(): vals[k]=(vals.get(k,0)+v)%P
 return {k:v for k,v in vals.items() if v}
def scale(d,c):
 return {k:v*c%P for k,v in d.items() if v*c%P}
def sumlin(d,func):return add(*(scale(func(k),v) for k,v in d.items()))
@lru_cache(None)
def vir(n,s,h):
 if not s:
  if n==0:return {s:h}
  if n<(-1 if h==0 else 0):return {(-n,):1}
  return {}
 k=s[0]; r=s[1:]
 if n<=-k:return {(-n,)+s:1}
 return add(sumlin(vir(n,r,h),lambda w:vir(-k,w,h)),scale(vir(n-k,r,h),n+k),{r:2*(n**3-n) if n==k else 0})
def scalar(s,t,h):
 out={t:1}
 for i in s:out=sumlin(out,lambda w:vir(i,w,h))
 return out.get((),0)
def rhs(s,r):
 val=1
 for i in s:val=val*(r+i-2)%P;r-=i
 return val
def project(r,h):
 S=list(parts(r-h,1 if h else 2))
 M=[[scalar(s,t,h) for t in S]+[rhs(s,r)] for s in S]
 acc=0
 for i,v in enumerate(M):
  assert v[i]
  k=pow(v[i],-1,P)
  acc+=k*v[-1]**2
  for j in range(i+1,len(M)):
   p=M[j]; M[j]=[(a-b*p[i]*k)%P for a,b in zip(p,v)]
 return acc%P
d=196883; z=pow(3,-1,P); L=13858*z
def contract(i,j):
 if i>j:return contract(j,i)
 if j<3:return d*d if i==j else d
 if i<3:return d*d*z if j==i+3 else d*(L+z)
 return d**2*z*z+d*L**2 if i==j else 2*d*L*z+d*z*z+899*d*L
def inner(a,b):
 return sum(contract(i,j)*x*y for i,x in enumerate(a) for j,y in enumerate(b))%P
K=[]
for r in range(15):
 v=[int(r==0),comb(r-1,3) if r>=4 else 0,int(r==4),int(r>=2),max(0,r-2),-int(r>=3)]
 for h in range(r):
  u=project(r,h)
  v=[(a-u*b)%P for a,b in zip(v,K[h])]
 K.append(v)
 print(r,[inner(K[i],v) for i in range(min(r,18-r)+1)])
for t in [12,14]:
 values={i:inner(K[i],K[t-i]) for i in range(t//2) if i!=1}
 print("Primary splits for total weight",t,values)
 assert all(x for i,x in values.items() if i or t==12)
 assert all(inner(K[i],K[j])==0 for i in range(t) for j in range(i) if i+j<12)
