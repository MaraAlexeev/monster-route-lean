"""Exact check for GlobalGeometry, using only the inputs displayed in the proof.
No tables of Monster counts, orders or characters are used. Standard Python 3.
"""
from fractions import Fraction as Q
from math import comb

# Pair theorem. Columns are p=1024(e,a) and r=1024(a,tau_e a).
pairs=[(256,256),(32,256),(0,256),(13,13),(4,4),(8,0),(4,32),(6,6),(5,13)]
# Local lattice counts. Each odd shortest line gives two axes.
odd=2*(253-77)*64+49152//2
fiber=2*odd
lines=24*23+759*64+49152
# Spectrum on the primary space, with the sign in the last column.
n,b=Q(47,192),Q(23,12)
d=196883
neg=(d+1-(300+lines-2*odd))//2
half=(Q(d+1,24)-2-Q(neg,16))*2
assert half.denominator==1
spec=[(b,1,1),(-Q(1,24),d-1-half-neg,1),(Q(11,24),half,1),(Q(1,48),neg,-1)]
def trace(k,signed=False):
    return sum(m*x**k*(s if signed else 1) for x,m,s in spec)
A,B=trace(2)/n,trace(3)/(b*n)
assert trace(1)==0 and (A,B)==(Q(13858,3),899)
a=n/d
c=b*a/A
det=(d+2)*(A+2*B)-4*A
g=((A+2*B)*n*a-2*A*b*c)/det
h=((d+2)*b*c-2*n*a)/det
# Ordinary and mixed moments before restoring the identity component.
t=lambda k:trace(k,True)
m=[1,0,a*n,c*b*n,3*(g*n**2+h*b**2*n)]
u=[a*t(0),c*t(1),g*n*(t(0)+2)+h*(b*t(1)+2*t(2))]
z=Q(16,3)
def shift(i,v):
    return sum(comb(i,j)*z**(i-j)*1024**j*v[j] for j in range(i+1))
mom=[shift(i,m) for i in range(5)]+[z*shift(i,m)+1024*shift(i,u) for i in range(3)]
def solve(rows):
    rows=[list(map(Q,row)) for row in rows]
    for j in range(len(rows)):
        k=next(k for k in range(j,len(rows)) if rows[k][j])
        rows[j],rows[k]=rows[k],rows[j]
        rows[j]=[v/rows[j][j] for v in rows[j]]
        for k,row in enumerate(rows):
            if k!=j: rows[k]=[x-row[j]*y for x,y in zip(row,rows[j])]
    return [row[-1] for row in rows]
# Interpolate indicators by eight moment tests and the signed discrepancy D.
def indicator(i):
    return solve([[p**k for k in range(5)]+[r*p**k for k in range(3)]
                  +[fiber*(j==2)-(j==5),int(j==i)] for j,(p,r) in enumerate(pairs)])
def mean_without_D(v):
    return sum(x*y for x,y in zip(v,mom))
diag,perp=map(indicator,[0,2])
assert diag[-1]<0
print('Coefficient of D in the diagonal test',diag[-1])
N=1/mean_without_D(diag)
L=N*mean_without_D(perp)
print('Axes',N,'perpendicular partners per axis',L,'swaps per partner',fiber)
assert sum(mean_without_D(indicator(j)) for j in range(9))==1
assert N*mean_without_D(indicator(5))==L*fiber
markings=N*L/(2*lines)
M24=138240*1771
Co0=2**12*M24*8292375
centralizer=2**24*Co0
assert all(x>0 and x.denominator==1 for x in [N,L,markings])
print('Markings',markings,'stabilizer',centralizer)
print('Group order',markings*centralizer)
