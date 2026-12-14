"""Exact arithmetic for TwoRounds.md."""
from itertools import product
from fractions import Fraction as F
def fifth(A):
 t=[]
 for i in range(5):
  w=(A+A)[i:i+5]
  for j,k in zip(('12345','14325','15324'),(F(89,3),4,-22)):
   l,m,r,d,e=[w[int(n)-1] for n in j]
   a,h=l+m,d+e
   if 'zz' in (a,h):
    v=nu if 'b' not in A else theta if r=='b' else eta
   elif r=='z':
    i0=(a if 'z' in a else h).replace('z','')
    v=(mu if i0=='b' else x)*(nu if 'b'in(a if 'z' in h else h) else mu)
   else:v=x*x*(mu if 'b'in A else x)
   t.append(k*v)
  for j,k in zip((1,2),(F(185,9),F(10,3))):
   g=w[0]+w[j]
   if g=='zz':v=b if 'b'in A else beta
   elif 'z'in g:continue
   else: v=(beta if 'b'in g else 1)*(mu if 'b'in A and 'b' not in g else x)
   t.append(k*v)
 return sum(t)
def fourth(A):
 V=(mu if 'b'in A else x)*x
 W=nu if 'b'in A else mu
 G=beta if 'b'in A else 1
 if A[0]==A[2] or A[1]==A[3]:return F(992,3)*V-116*W+F(40,3)*G
 return F(148,3)*V+F(496,3)*W+F(965,9)*G
def tr(a,d,y):
 A=x if a=='a' else mu
 D=x if d=='a' else mu
 Y=x if y=='a' else mu
 return (fifth(a+'z'+d+'z'+y)-A*fourth('z'+d+'z'+y)-D*fourth(a+'zz'+y)+A*D*899*Y)
c=F(10,87);k=F(788,29)
# Letter a is u and letter b is its square. mu,nu,eta,theta denote m,n,h,j.
assert c == F(40,3)/116 and k == (F(992,3)-1798+F(13858,3))/116
assert 90+(26*k+88)*c == F(152490,841)

# Degree at most three in x, two in mu and one in each other variable.
for x,mu,nu,eta,theta,beta,b in product(range(4),range(3),*[range(2)]*5):
 p,q,r=[tr(*w) for w in ('aaa','aab','aba')]
 assert 3*p == 10*beta-78*mu*x-42*nu+1704*x**3-280*x
 assert 3*q == 10*b-290*beta*x-54*eta-54*mu**2+1704*mu*x*x+10*mu-24*nu*x+12*theta
 assert 3*r == 10*b-20*beta*x+24*eta-318*mu**2+1704*mu*x*x-260*mu+240*nu*x-66*theta
 assert q-r == 90*(mu-x*beta)-26*(eta-theta)-88*(x*nu-mu**2)
for y in range(3):
 mu=c+k*y
 assert 30*mu-234*mu*y-126*mu**2+5112*y*y-840*y == F(60,841)*(1-564*y)*(25+2343*y)
y=F(1,564)
assert c+k*y == 92*y
mu=92*y
b=92**2*y
eta=theta=c*b+k*mu**2
assert 10*b-290*mu-54*eta-54*mu**2+1704*mu*y+10*mu-24*mu**2+12*theta == 0
assert 10-42*c != 0
print("All three traces, subtraction, factorization and equality checks passed.")

# Extra contraction in OneRoundControl.md. Y=F_v. The words a,b,z denote V,Y,Z.
for x,mu,nu,eta,theta,beta,b in product(range(4),range(3),*[range(2)]*5):
    trV2 = fifth('aazbz')+fifth('aabzz')
    trV = fourth('azbz')+fourth('abzz')
    trY = 380*mu**2+F(148,3)*theta+F(1085,9)*b
    low = theta-29*x*nu+mu*(mu-29*x*x)
    lhs = (-18*trV2-8*x*trV+4*trY
           + (F(10,3)+594*x*x-22*mu)*899*mu+F(10,3)*low)
    assert lhs == F(47,3)*tr('a','a','b')+F(1984,9)*mu*(10+2364*x*x-87*mu)
x=beta=nu=theta=0
mu,b,eta=F(10,87),F(1,10),F(3623,136242)
assert tr('a','a','a')==tr('a','a','b')==0
assert mu+F(1,3)>0 and b/3>mu**2 and tr('a','b','a')!=0
print("One-round contraction verified. The missing scalar is",tr('a','b','a'))
