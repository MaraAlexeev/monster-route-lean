# SPDX-License-Identifier: Apache-2.0
"""Gram of two operators on the fourth-primary space. Python standard library."""
from global_sixth import Q, dim
from higher_graphs import close
# A pair on the left is joined to a pair on the right by one of
# the six terms of the orthogonal projection to G.

def proj(a,b,c,d,v):
 for i,j in [(c,d),(d,c)]:
  yield Q(7,324),[(a,i),(b,j)]
  yield Q(1,324),[(a,v),(i,v),(b,v+1),(j,v+1),(v,v+1)]
 yield -Q(13865,162*dim),[(a,b),(c,d)]
 yield -Q(2704,162*13858),[(a,v),(b,v),(c,v+1),(d,v+1),(v,v+1)]
# Join a,b,c,d and the shared x leg 8 by either primary tensor.
# Vertices of degree two are contracted by close.
def slot(a,b,c,d,v,case):
 if case=='U':return [(a,v),(c,v),(v,8),(b,d)]
 return [(b,v),(c,v),(a,v+1),(d,v+1),(v,v+2),(v+1,v+2),(v+2,8)]
def gram(a,b):
 w=slot(0,1,2,3,10,a)+slot(4,5,6,7,13,b)
 return sum(x*y*close(A+B+w) for x,A in proj(0,1,4,5,20) for y,B in proj(2,3,6,7,22))/dim/3**(1+(a=='V')+(b=='V'))
if __name__=='__main__':
 X,Y,Z=gram('U','U'),gram('U','V'),gram('V','V')
 if not __debug__:raise RuntimeError('Keep assertions on')
 assert X==Q(1076279204,369) and Y==Q(-170,3)*X and Z==Q(170,3)**2*X
 assert Y/X+Q(2,3)==-56
 print(X,Y,Z)
 print('primary ratio',Y/X, Z/X, 'det',X*Z-Y*Y,'full ratio',Y/X+Q(2,3))
