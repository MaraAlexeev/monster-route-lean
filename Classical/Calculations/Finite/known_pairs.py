# SPDX-License-Identifier: Apache-2.0
"""Independent existence comparison from the local CTblLib table.
Requires the adjacent project parser and the supplied character table.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
out=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(out/'AxisMoments'))

from fusion_depth import read_table, product_mean
from molien import power
if not __debug__:raise RuntimeError('Run without -O')
sizes, rows, chi=read_table()
N=sum(sizes)
threes=[i for i in range(1,194) if power[3][i]==0]
thirteens=[i for i in range(1,194) if power[13][i]==0]
targets=[i for i in range(1,194) if N//sizes[i]==59]
assert [chi[i] for i in threes+thirteens+targets]==[782,53,-1,11,-2,0,0]
for i in threes:
    for j in thirteens:
        assert all(isinstance(a[i],int) and isinstance(a[j],int) for a in rows)
        vals=[]
        for k in targets:
            # The integer class constant is unchanged by averaging Galois conjugates.
            s=sum(Q(a[i]*a[j],a[0])*product_mean(a[k],1) for a in rows)
            vals.append(Q(sizes[i]*sizes[j],N)*s)
        assert vals[0]==vals[1] and vals[0].denominator==1 and vals[0]>0
        print('character values',chi[i],chi[j],'factorizations per fixed target',vals[0])
