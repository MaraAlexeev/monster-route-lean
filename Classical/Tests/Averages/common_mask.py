"""Exact three-array certificate. Standard library only."""
from fractions import Fraction as Q
from pathlib import Path
import runpy
import sys
from review.recheck import A, N, read_W, forms

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

control = Path(__file__).resolve().parents[1] / "Cubic/control/check.py"
sys.path.insert(0,str(control.parent))
ell = -Q(7,3)
# One-based blocks 1,2,8. Mask zero on the primary line and all other blocks.
y = {0:1, 1:2, 7:3}

def check(label):
    sys.argv = [str(control)] + ([label] if label else [])
    data = runpy.run_path(str(control))
    d,r,t,n,a,W,I = (data[k] for k in ("d","r","t","n","a","W","I"))
    assert t == Q(1,6) and all(r[i]+t == Q(i+1,15) for i in I)
    U,H = read_W(d,r,n,a,W)
    M = forms(d,r,n,a,U,H)
    L0, cap = Q(0), Q(0)
    w = {j:(19+18*(r[j]+t))*y[j] for j in y}
    for j in y:
        for k in y:
            e,D = d[j]*int(j==k), d[j]*d[k]
            assert U[j,k] == data["K"][j+1][k+1]
            L0 += y[j]*y[k]*(t*M[j,k][0]+M[j,k][1])
            T = A/(899-ell)*(U[j,k]-ell*e-(A-ell)*D/N)-D*r[j]*r[k]/n
            cap += w[j]*w[k]*T/24
    bound = L0+cap
    print(label or "default", "floor(L0), floor(cap), floor(upper bound)",
          L0//1,cap//1,bound//1)
    assert cap >= 0 and bound < -92963801
    if label == "--global":
        # Alternative one-block bound from Reviewer 2.
        j = 2
        assert (d[j],r[j],min(r)) == (1031,Q(1,30),-Q(1,10))
        D = d[j]
        alpha = Q(7963,7440)
        beta = -Q(1782263697149,72633000)
        for arg in (0,1,U[j,j]):
            cap3 = A/(899-ell)*(arg-ell*D-(A-ell)*D**2/N)-Q(D**2,825)
            value = (Q(976,15)*arg+Q(92,15)*Q(D**2,825)
                     +Q(704,5)*D-Q(14,9)*D**2+Q(66,5)*cap3)
            assert value == 124*(alpha*arg+beta)
        assert U[j,j] < 26440 and alpha*26440+beta < 3761 and H[j,j] > 5927
        print("Single-block total < 26440, weighted total > 5927, allowed < 3761")
    return d,r,t,n,a

cases = [check(case) for case in ("--global","","--base")]
assert cases[0] == cases[1] == cases[2]
print("The same affine bound excludes their full convex hull.")
