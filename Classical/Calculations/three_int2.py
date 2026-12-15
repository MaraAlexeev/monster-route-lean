# SPDX-License-Identifier: Apache-2.0
from three_interior import *
P2=S.expand(P.subs(h,2))
M3=M(3,0)+b*M(2,0)+d*M(1,0)+o*M(0,0)
M4=M(4,0)+b*M(3,0)+d*M(2,0)+o*M(1,0)
# Multiply by 2P0P2
MM=2*o*P2
A=S.expand((2*M3-M4)*P2)
B=S.expand(M4*o)
R={ij:S.expand(m*MM-A*(h**j*int(i==0)+h**i*int(j==0))-B*(h**j*2**i+h**i*2**j)) for ij,m in N.items() for i,j in [ij] if i<=2}
def W(i,j):return R[max(i,j),min(i,j)]
I=[S.expand(-(G[2]+b*G[1]+d*G[0]))]
J=[S.expand(G[2]+(b+2)*G[1]+(4+2*b+d)*G[0])]
# multiply by MM in summing interior moments.
H=[S.expand(I[0]*P2+J[0]*o),S.expand(2*J[0]*o)]
for i in range(7):
    H.append(S.expand(2*H[-1]-G[i]*MM) if i<4 else S.expand(-b*H[-1]-d*H[-2]-o*H[-3]))
for i in range(3):
    for j in range(i):
        for k in range(3):
            p=S.Poly(W(j,k),h)
            q=S.Poly(W(i,k),h)
            ans=sum(v*H[u+i] for (u,),v in p.terms())-sum(v*H[u+j] for (u,),v in q.terms())
            print(i,j,k,S.factor(ans),flush=True)
