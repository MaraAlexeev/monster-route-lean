# SPDX-License-Identifier: Apache-2.0
import sympy as S
from math import comb
h,t,z,b,d=S.symbols('h t z b d')
R=S.Rational
u=3*t*(2-t)
a=2-2*t
v=h-t
def tr5(word):
    def dot(i,j):return [u,0,1][i+j]
    def f(i,j,k):
        assert i+j+k<=2
        return [a*u,0,v][i+j+k]
    def tree(i,j,k,l,m):
        def prod(i,j):
            x=i+j
            if x==2:return 0,v/u
            if x==1:return 1,v
            return 0,a
        n,l1=prod(i,j); o,l2=prod(l,m)
        return l1*l2*f(n,k,o)
    out=0
    for i in range(5):
        q,w,e,r,y=word[i:]+word[:i]
        out+=30*tree(q,w,e,r,y)+4*tree(q,r,e,w,y)-22*tree(q,y,e,w,r)+R(62,3)*dot(q,w)*f(e,r,y)+R(10,3)*dot(q,e)*f(w,r,y)
    return S.expand(out)
m={(0,0):4620,(1,0):900*v,(2,0):166*a*v+50*v*v+322*u/3,(1,1):332*v*v-116*a*v+40*u/3,(3,0):tr5((0,0,0,1,1)),(2,1):tr5((0,0,1,0,1))}
def mix(i,j):
    return S.expand(sum(comb(i,k)*comb(j,l)*m[max(k,l),min(k,l)]*t**(i+j-k-l) for k in range(i+1) for l in range(j+1)))
N={ij:mix(*ij) for ij in m}
def M(i,j):return N[max(i,j),min(i,j)]
r=h*(2-h)
q=r*(8-40*h+36*h*h+168*t+72*t*h+288*t*t)
w=r*(72+108*r)
P0=-S.expand(sum((2*M(i+1,0)-M(i+2,0))*j for i,j in [])) # dummy
A=[196883,0,13858*u/3,899*a*u,644*a*a*u/3+2050*u*u/9,175*a**3*u/3+1075*a*u*u/9]
L=[S.expand(sum(comb(i,k)*t**(i-k)*A[k] for k in range(i+1))-(2-t)**i) for i in range(6)]
G=[S.expand(2*L[i+1]-L[i+2]) for i in range(4)]
o=S.cancel(-(G[3]+b*G[2]+d*G[1])/G[0])
P=h**3+b*h**2+d*h+o
N[3,1]=S.expand(h*(M(3,0)+b*M(2,0)+d*M(1,0)+o*M(0,0))-b*M(2,1)-d*M(1,1)-o*M(1,0))
N[2,2]=S.expand(M(3,1)-q/2)
N[4,0]=S.expand(w/2+M(3,1)+3*q/2)
if __name__=='__main__':
    print('P=',P)
    print('rows')
    for a,b1 in N.items():print(a,S.factor(b1))
    print('G',*[S.factor(i) for i in G],sep='\n')
    print('weighted symmetry')
    def red(v):
        c=S.rem(v,P,h)
        return S.factor(sum(i*j for i,j in zip(G,S.Poly(c,h).all_coeffs()[::-1])))
    for i,j,k in [(1,0,0),(2,0,0),(2,1,0),(1,0,1)]:
        print(i,j,k,red(h**i*(2*M(j+1,k)-M(j+2,k))-h**j*(2*M(i+1,k)-M(i+2,k))))
