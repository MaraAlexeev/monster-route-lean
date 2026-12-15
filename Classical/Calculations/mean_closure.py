# SPDX-License-Identifier: Apache-2.0
"""Cubic contraction test for closure, standard library. Keep assertions on."""
from fourth_action import proj,close,Q,dim

def skew(a,b,c,d,v):
 for (i,j),f in [((c,d),1),((d,c),-1)]:
  yield Q(f,1692),[(a,i),(b,j)]
  yield Q(f,1692),[(a,v),(i,v),(b,v+1),(j,v+1),(v,v+1)]

# H_ab is symmetric, Z_cd is skew, p,q are inputs. Each F uses 1/sqrt(3).
def slot(a,b,c,d,p,q,v,k):
 if k==0: # [F_(x*x),Z]
  yield Q(2,3),[(a,v),(c,v),(b,d),(v,v+1),(p,v+1),(q,v+1)]
 if k==1: # [F_x^2,Z]
  yield Q(2,3),[(a,v),(p,v),(v,v+1),(c,v+1),(q,v+1),(b,d)]
 if k==2: # [F_x, Pi{F_x,Z}]
  for f,w in skew(v+2,b,v+3,d,v+4):
   yield Q(4,3)*f,w+[(a,v),(p,v),(v,v+2),(c,v+1),(q,v+1),(v+1,v+3)]
 if k==3: # x times Zx, symmetrized
  yield Q(1),[(a,p),(b,c),(d,q)]

def gram(i,j):
 s=0
 for x,y,z,w in [(8,8,9,9),(8,9,8,9),(8,9,9,8)]:
  for f,A in slot(0,1,2,3,x,y,10,i):
   for g,B in slot(4,5,6,7,z,w,16,j):
    for m,C in proj(0,1,4,5,22):
     for r,D in skew(2,3,6,7,24):
      s+=f*g*m*r*close(A+B+C+D)
 return s

if __name__=='__main__':
 assert __debug__
 C=[[gram(i,j) for i in range(4)] for j in range(4)]
 for row in C:print(' '.join(map(str,row)))
 w=[1,-6,Q(47,13),-44]
 print([sum(x*y for x,y in zip(row,w)) for row in C])
 assert all(sum(x*y for x,y in zip(row,w))==0 for row in C)
