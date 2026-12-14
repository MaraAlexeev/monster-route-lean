# SPDX-License-Identifier: Apache-2.0
"""Correlation test. First run the exact charge-two verification."""
import sys,runpy
from pathlib import Path
from fractions import Fraction as F
folder=Path(__file__).resolve().parents[1]/"control"
sys.path.insert(0,str(folder))
sys.argv=[str(folder/"check.py"),"--global"]
data=runpy.run_path(sys.argv[0])
d,r,n,W,I,w=[data[k] for k in ['d','r','n','W','I','w']]
target=sum(z*(899-(r[i]*r[j]+r[j]*r[k]+r[k]*r[i])/n) for (i,j,k),z in W.items())
small=3*sum(d[j]*d[k]*sum(d[i]*w[i,j,k] for i in I)**2 for j in I for k in I)
var=24*6*2*sum(d)**6*max(w.values())**4
print("Third-trace target",float(target))
print("Paired terms mean bound",float(small),"other terms second moment bound",float(var))
assert target>800*10**9
assert small<67*10**6
assert var<(9*10**6)**2
assert F(21,1000)/2 > F(76,8000)
assert max((1+ri/(F(5,3)))**2*(1-2*ri/F(5,3))*F(5,3)**2/n for ri in r)<4
# Simultaneous with the stronger projector tests.
assert var<(9*10**6)**2
assert 3*small+11*sum(d)**3*max(w.values())**2+9*10**6<215*10**6
assert F(18*81*21,10**7)<F(5534,100000)**2
assert F(89,100)**2*(F(5,3)**2/n)*(1+F(23,50))**2*(1-2*F(23,50))<F(65,100)**2
assert F(56,1000)-F(5534,100000) > (F(65,100)+F(56,1000))*F(9,10000)
assert F(215,8000)**2<F(8,10000)
print("Simultaneous comparison and correlation margins verified")
