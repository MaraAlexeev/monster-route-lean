"""Exact skew bounds with an arbitrary diagonal mask and affine slice weight."""
import sys,runpy
from pathlib import Path
from fractions import Fraction as Q
folder=Path(__file__).resolve().parents[1]/"Cubic"/"control"
sys.path.insert(0,str(folder))
sys.argv=[str(folder/"check.py"),"--global"]
data=runpy.run_path(sys.argv[0])
d,r,n,W,I,M,a,K,A=[data[k] for k in ['d','r','n','W','I','M','a','K','A']]
def entries(j,k,sq=0,o=0):
    rep=d[j]*int(j==k)
    D=d[j]*d[k]
    b,c=r[j],r[k]
    V=b*c*D/n # sum (b*b,c*c)
    U=K[j+1][k+1] # sum ||b*c||^2
    H=sum(r[i]*W[i,j,k] for i in I)+a*b*b*rep/n # sum (b*c,X(b*c))
    def pair(i,l,s,t):
        return V+sq if i==l else U
    def tree(i,l,m,s,t):
        if m==0:return a*V+o if i==l else H
        if not i*l:return (b if i+l==1 else c)*pair(i+l,m,s,t)
        if not s*t:return (b if s+t==1 else c)*pair(i,l,m,s+t)
        raise ValueError
    def metric(i,l,m,s,t):
        if not i*l:return 0
        return (D if i==l else rep)*(c if i==l==1 else b)
    def single(i,l,m,s,t):
        return (Q(89,3)*tree(i,l,m,s,t)+4*tree(i,s,m,l,t)-22*tree(i,t,m,l,s)
                +Q(185,9)*metric(i,l,m,s,t)+Q(10,3)*metric(i,m,l,s,t))
    w=[0,1,2,1,2]
    fifth=sum(single(*(w[i:]+w[:i])) for i in range(5))
    fourth=Q(992,3)*U-116*(V+sq)+Q(1930,9)*rep+Q(40,3)*D
    return U,H,fourth,fifth
blocks={(i,j):entries(i,j) for i in I for j in I}
assert all(blocks[i,j]==blocks[j,i] for i in I for j in I)
def run(p,q):
    Num={};Den={}
    for j in I:
        for k in I:
            U,H,G,T=blocks[j,k]
            B=p*U+q*H
            Den[j,k]=int(j==k)*d[j]*(A*p+899*r[j]*q)-B
            adj=Q(496,3)*(r[j]+r[k])*U-116*H+Q(40,3)*r[j]*int(j==k)*d[j]
            Num[j,k]=p*(899*U-G)+q*(adj-T)
    assert sum(Den.values())==sum((p+q*z)*z*z*b/n for z,b in zip(r,d))
    assert sum(Num.values())==sum((p+q*z)*z*z*(a*z-z*z)*b/n**2 for z,b in zip(r,d))
    def rank(S):
        for i in I:
            if S[i,i]<0: return ('negative pivot',i,float(S[i,i]))
            if not S[i,i]:
                assert all(not S[i,j] for j in I if j>i)
                continue
            for j in range(i+1,len(d)):
                for k in range(i+1,len(d)):
                    S[j,k]-=S[j,i]*S[i,k]/S[i,i]
        return 'PSD'
    print('affine weight',str(p),str(q))
    for sign,k in [(1,Q(-1,3)),(-1,Q(845,3))]:
        print("negative diagonals",[(j+1,float(sign*(Num[j,j]-k*Den[j,j]))) for j in I if sign*(Num[j,j]-k*Den[j,j])<0])
        print(' K bound',k,rank({u:sign*(z-k*Den[u]) for u,z in Num.items()}))
run(1,0)
run(-min(r),1)
run(max(r),-1)

for y in [(0,0),(1,0),(0,1)]:
    z=entries(2,2,*y)
    base=entries(2,2)
    print(y,[str(i-j) for i,j in zip(z,base)])
U,H,G,T=base
print([str(v) for v in base])
j=2
D=d[j]
b=r[j]
p=Q(1,10)
adj=Q(496,3)*2*b*U-116*H+Q(40,3)*b*D
den=D*(A*p+899*b)-p*U-H
print("mask result",p*(899*U-G)+adj-T+den/3)
print("s upper",float((U+Q(7,3)*D-(A+Q(7,3))*D**2/196883)/(899+Q(7,3))*A-(D*b)**2/n))
V=(D*b)**2/n
J=a*V
assert G==Q(992,3)*U-116*V+Q(1930,9)*D+Q(40,3)*D**2
assert T==Q(248,3)*b*U+Q(23,3)*H-36*b*V+4*J+Q(20,3)*b*D**2+65*b*D
L=p*(899*U-G)+adj-T+den/3
s_upper=(U+Q(7,3)*D-(A+Q(7,3))*D**2/196883)/(899+Q(7,3))*A-V
assert -515179<L<-515178 and s_upper<18662
assert L+(116*p+36*b-4*min(r))*s_upper<-268800
print("Even allowing arbitrary square sums",float(L+(116*p+36*b-4*min(r))*s_upper))
# Polarized formula for L/4 at p+q*r_i.
for (j,k),(U,H,G,T) in blocks.items():
    b,c=r[j],r[k]
    rep=d[j]*int(j==k)
    D=d[j]*d[k]
    V=b*c*D/n
    J=a*V
    for p,q in [(1,0),(0,1)]:
        lhs=p*(899*U-G)+q*(Q(496,3)*(b+c)*U-116*H+Q(40,3)*b*rep-T)
        lhs+=((A*p+899*b*q)*rep-p*U-q*H)/3
        rhs=(142*p+31*q*(b+c))*U-31*q*H+(29*p+Q(9,2)*q*(b+c))*V-q*J
        rhs-=Q(5,6)*(4*p+q*(b+c))*D
        rhs+=(Q(994,3)*p+62*q*b)*rep
        assert lhs==4*rhs
print("Polarized formula agrees on all entries.")
