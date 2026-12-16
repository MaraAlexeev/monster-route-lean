# SPDX-License-Identifier: Apache-2.0
"""Print the two real support and sign patterns used in Gauge.md as an SVG."""
from gauge import A, D

common = sorted(D[1] & D[2])
print("""<svg xmlns="http://www.w3.org/2000/svg" width="700" height="376" viewBox="0 0 700 376" role="img" aria-labelledby="rt rd">
<title id="rt">Two overlapping sixteen by sixteen squares</title>
<desc id="rd">The first and second powers of the coordinate rotation modulo three. Each grid has 24 rows and columns. Both have a dense square, and twelve rows of the two squares have the same coordinate labels. Navy denotes one and gold denotes minus one.</desc>
<rect width="700" height="376" rx="12" fill="#eff4f1"/>
<g font-family="system-ui,sans-serif" text-anchor="middle" fill="#163144">
<text x="154" y="33" font-size="22" font-weight="600">One turn</text>
<text x="546" y="33" font-size="22" font-weight="600">Two turns</text>""")
for j, x in ((1,22),(2,414)):
    rows = common + sorted(D[j]-set(common)) + sorted(set(range(24))-D[j])
    cols = sorted(D[-j]) + sorted(set(range(24))-D[-j])
    if j == 1:
        cols.reverse()
    print(f'<rect x="{x}" y="52" width="264" height="264" fill="white" stroke="#bbccca"/>')
    for v, color in ((1, "#163f59"), (2, "#c07a28")):
        path = ''.join(f'M{x+11*c+1} {53+11*r}h9v9h-9Z' for r,i in enumerate(rows)
                       for c,k in enumerate(cols) if A[j][i,k] == v)
        print(f'<path fill="{color}" d="{path}"/>')
    print(f'<rect x="{x+(88 if j==1 else 0)}" y="52" width="176" height="176" fill="none" stroke="#168478" stroke-width="3"/>')
for row in range(12):
    print(f'<path d="M290 {57.5+11*row}h120" stroke="#168478" stroke-width="1.5"/>')
print("""<rect x="299" y="86" width="102" height="64" rx="8" fill="#eff4f1"/>
<text x="350" y="111" font-size="18" font-weight="600">12 shared</text>
<text x="350" y="135" font-size="18" font-weight="600">rows</text>
<rect x="211" y="339" width="16" height="16" fill="#163f59"/>
<text x="252" y="353" font-size="19">+1</text>
<rect x="320" y="339" width="16" height="16" fill="#c07a28"/>
<text x="361" y="353" font-size="19">−1</text>
<rect x="429" y="339" width="16" height="16" fill="white" stroke="#bbccca"/>
<text x="464" y="353" font-size="19">0</text></g></svg>""")
