# SPDX-License-Identifier: Apache-2.0
"""4B crossing. Rational checks of the scalar proof, not construction of a VOA."""
from fractions import Fraction as F
x,c=4371,96256
h,q,l=F(1,10),F(3,5),F(3,2)
t,mu=F(7,20),F(3,7)
ft=F(47,4)
r=ft-2*t
p=1938
# tr A_f1 A_f2 = 68(f,f1)(f,f2)
assert (x*l*l-38*ft)/ft**2==68
w=int(68*t*t/h**2)
assert 68*t*t==h*h*w
m=p-w
n=x-2-2*m-w
trB=2*c*t/ft
offsetB=(4*c-2406*ft)/ft**2
trBB=2406*t+offsetB*t**2
assert offsetB==2584
assert (trBB-4)-h*(trB-2)==p*q*(q-h)
n1=(trB-2-p*q)/h
cross=(offsetB*t*t-2*h*q*w)/(h*h)
single=n1-cross-w
k=c-2-2*p-2*single-cross-1
assert (w,m,n,n1,cross,single,k)==(833,1105,1326,45696,21658,23205,24309)
print('W,Y,Z,N',w,m,m,n)
print('C mixed, single, D primary',cross,single,k)
# tr A_a A_b A_c constants checked on f,a,b and f,f,f
assert 5*2+4*ft==38*l
assert 5*2*ft+12*ft**2+8*ft**3==x*l**3
g=4*t/h
L=g*mu
assert L==6
delta=(38*mu-2*mu*mu)/2
assert delta==L*m/w
assert q/mu*F(2,21)==F(2,15)
assert q/mu*F(2,21)*F(3,7)==2*h*h/t
gamma=(w+2)/F(7)+7*delta
assert gamma==(l-2*h)**2*w/r + 2*h*h*w/t
# U=(J+2I)/7+7F+7H/2, F(T)=sum_i L_i T L_i
beta=(g-F(2,7)-F(7,2)*L)/7
traceF=delta*w/2
traceF2=(m*L*L+m*L*beta)/2
assert beta==F(-51,49)
traceU=(w+w*(w+1))/F(7)+7*traceF+F(7,2)*m*L
assert traceU==w*gamma
traceU2=(3*w*(w+2)/F(49) + 49*traceF2 + F(49,4)*m*L**2
         +2*(w*delta+2*traceF) + 2*m*L + 49*m*L*beta)
T=traceU-gamma-2*m*g
S=traceU2-gamma**2-2*m*g*g
print('delta beta gamma',delta,beta,gamma)
print('tr U, tr U² on W, tr Λ, tr Λ²',traceU,traceU2,T,S)
assert (T,S)==(114660,573300)
# The two product maps used in the proof
for dim, size, shift, sign, value in [(cross,m,14,-1,10),(single,n,10,1,12)]:
 alpha=(l-h)*(l-h if size==m else l)/r
 tr=m*size*alpha
 tr2=m*size*alpha**2 + g*shift*k+(g*sign-shift)*T-sign*S
 print('target dim, tr, tr², rates',dim,tr,tr2,value,19-value)
 assert tr==value*dim and tr2==value**2*dim
 assert tr*tr==dim*tr2
 # A changed free scalar breaks the equalities
 assert tr*tr!=dim*(tr2-sign)
# Nonzero commutators, Frobenius metric
assert 2*mu**2*10==F(180,49)
