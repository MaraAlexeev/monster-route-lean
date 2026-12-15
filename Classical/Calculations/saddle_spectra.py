# SPDX-License-Identifier: Apache-2.0
"""Saddle spectra in minimal models 7 and 8. Exact arithmetic, standard library.

Use the local project's signed_spectra.py for the modular equations.
The only change to the two lists of terms is allowing h>1 at grade two.
No software algebra system or optimizer required.
"""
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1] /
                       'AxisMoments'))
import signed_spectra as ss


def columns_for_saddle(m, cutoff):
    assert m in (7, 8) and 2 <= cutoff <= ss.MAX_GRADE
    data = ss.labels(m)
    D = 24*m*(m+1)

    def terms(start, label):
        weight, _, coeffs = data[label]
        return [(start+2*j, weight+D*j, mult)
                for j, mult in enumerate(coeffs)
                if mult and start+2*j <= 2*cutoff]

    table = {}
    for k, (h, partner, _) in data.items():
        delta = 2*(data[partner][0]-h)//D
        for n in range(cutoff+max(0,-delta)//2+1):
            if n == 1 or h > D*n:
                continue
            left = terms(2*n,k)
            right = terms(2*n+delta,partner)
            assert 2*n+delta > 0 and (left or right)
            table[n,k] = (left,right,1 if k%2 else -1)
    keys = sorted(table,key=lambda p:(D*p[0]-data[p[1]][0],p),reverse=True)
    assert keys[-1] == (0,1)
    return keys,[table[k] for k in keys]


def solve(m, cutoff):
    keys, columns = columns_for_saddle(m, cutoff)
    cols = len(keys)
    half, one = [[i for i, (_,right,_) in enumerate(columns)
                  if right and right[0][0] == start] for start in (1,2)]
    basis = {}

    def insert(pivots, row):
        rem = ss.remainder(row, pivots)
        if rem:
            pivots[min(rem)] = rem

    for row in ss.equations(m, cutoff, columns):
        insert(basis,dict(enumerate(row)))
    for i in one:
        insert(basis,{i:1})
    print('index',m,'cutoff',cutoff,'unknowns',cols-1)
    solutions = []
    for ground in half:
        pivots = dict(basis)
        for i in half:
            insert(pivots,{i:1,cols-1:-int(i==ground)})
        assert cols-1 not in pivots
        free = [i for i in range(cols) if i not in pivots]
        labels = [keys[i] for i in free[:-1]]
        assert labels == ([(2,20),(3,25)] if m==7 else
                          [(2,20),(3,28),(5,37),(2,23)])
        forms = {}
        for i in reversed(range(cols)):
            if i not in pivots:
                forms[i] = tuple(int(i==j) for j in free)
                continue
            row = pivots[i]
            forms[i] = tuple(-Q(sum(a*forms[j][k] for j,a in row.items() if j!=i),row[i])
                             for k in range(len(free)))
        assert all(a == int(a) for form in forms.values() for a in form)
        forms = {keys[i]:tuple(map(int,v)) for i,v in forms.items()}
        row = forms[2,2*m+3]
        assert row[:-1] == ((-4,-2) if m==7 else (-2,-2,-1,-5))
        assert 0 <= row[-1] <= 5
        for params in product(*(range(1+row[-1]//(-d)) for d in row[:-1])):
            values = {label:sum(t*b for t,b in zip(v,(*params,1)))
                      for label,v in forms.items()}
            if min(values.values())<0:
                continue
            row2 = tuple(sorted((k,v) for (n,k),v in values.items() if n==2))
            assert sum(x for _,x in row2)==196883
            assert sum(x*(-1)**(k-1) for k,x in row2)+1==4372
            print('   ',keys[ground],params, 'h>1:',[(k,v) for k,v in row2 if v and k>2*m+1])
            solutions.append((keys[ground],params,row2))
    assert len(solutions)==(5 if m==7 else 9)
    return solutions


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for m in (7,8):
        initial=solve(m,4)
        assert initial == solve(m,6)
