# SPDX-License-Identifier: Apache-2.0
"""Print the 24 positions grouped by the three combined tests in ThreeTests.md."""
from itertools import product
import fromflag as f

rows = [(4, 7, 11), (7, 8, 12), (8, 10, 11)]
cols = list(product((0, 1), repeat=3))
words = [f.code[f.points(v)] for v in rows]
groups = {s: [i for i in range(24) if tuple(w >> i & 1 for w in words) == s]
          for s in cols}
assert all(len(v) == 3 for v in groups.values())
print("""<svg xmlns="http://www.w3.org/2000/svg" width="740" height="348" viewBox="0 0 740 348" role="img" aria-labelledby="t d">
<title id="t">Three sign changes group 24 positions into eight triples</title>
<desc id="d">Each column gives three positions with the same three signs. A shaded minus changes a sign. The first column contains P2, P5, P6. The last contains the three points at infinity.</desc>
<rect width="740" height="348" rx="14" fill="#eff4f1"/>
<g text-anchor="middle" font-family="system-ui,sans-serif" fill="#163144">
<text x="95" y="43" font-size="19" font-weight="650">Affine points</text>
<text x="454" y="43" font-size="19" font-weight="650">Signs on the 24 positions</text>""")
for j, row in enumerate(rows):
    label = ' · '.join(str(q) for q in row)
    print(f'<text x="95" y="{86+43*j}" font-size="22">{label}</text>')
for k, s in enumerate(cols):
    x = 216 + k*68
    for j, v in enumerate(s):
        y = 77+43*j
        fill, ink = ('#146b61', '#fff') if v else ('#fff', '#334f61')
        print(f'<rect x="{x-30}" y="{y-19}" width="60" height="38" rx="4" fill="{fill}"/>')
        print(f'<text x="{x}" y="{y+9}" font-size="27" fill="{ink}">{"−" if v else "+"}</text>')
    for j, p in enumerate(groups[s]):
        name = ("P" if p < 12 else "L") + str(1+p%12)
        print(f'<text x="{x}" y="{232+j*39}" font-size="21">{name}</text>')
print("""<path d="M22 196H718" stroke="#8ba7a4"/>
<text x="95" y="249" font-size="19" font-weight="650">Positions with</text>
<text x="95" y="275" font-size="19" font-weight="650">those signs</text>
</g></svg>""")
