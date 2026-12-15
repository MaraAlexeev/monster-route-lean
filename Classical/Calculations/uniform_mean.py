# SPDX-License-Identifier: Apache-2.0
"""Exact scalar coefficients of UniformMean, after the two operator identities."""
from fractions import Fraction as Q
l,b=Q(141,13),Q(102,13)
# Columns n,t^2,v,t*s,||T_y Z||^2,m
D=[25-17,-75+17*6+5*9-208*3+1128,17,-34-30+208,5,Q(121,3)+Q(2,3)]
E=[-1+5,3-5*6+7*9-104*3+564,-5,10-42+104,7,-29]
assert D==[8,576,17,144,5,41] and E==[4,288,-5,72,7,-29]
n,t,v,s,w,m=[29*a+41*c for a,c in zip(D,E)]
assert m==0
n,t,h,k=n-v*b/3,t-s*b+w*b*b,l*(s-2*w*b),v*l
assert (n,t,h,k)==(Q(-4644,13),Q(-138672,169),Q(639576,169),288*l)
d=w*l*l/4-564*29
e=w*l*l/2-564*41
assert d==Q(-617016,169) and e==Q(386340,169)
assert e>0 and d+e/2<0 and t<0
c=2*d+e-h*h/(4*t)
assert c==Q(-69795,107) and -n/k==Q(43,376)
print("L_A lower coefficients", -n/k, -c/k)
n,t,v,s,w,m=[5*a+17*c for a,c in zip(D,E)]
assert (n,t,v,s,w,m)==(108,7776,0,1944,144,-288)
assert t-s*s/(4*w)==1215
assert Q(564*27,n)==141 and Q(-m*564,n)==1504 and 141+1504*3==4653
