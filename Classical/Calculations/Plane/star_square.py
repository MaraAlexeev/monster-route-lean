# SPDX-License-Identifier: Apache-2.0
"""Draw two graphs used in the sign argument. Run from any directory."""
from math import cos, sin, pi
from pathlib import Path

ink, green, gold = "#163144", "#09685b", "#964019"
out = ['''<svg xmlns="http://www.w3.org/2000/svg" width="760" height="372"
viewBox="0 0 760 372" role="img" aria-labelledby="title desc">
<title id="title">A square of characters and the three exceptions at zero</title>
<desc id="desc">The three certified edges from 4 through 6 and 7 to 5 imply the fourth.
At zero the possible exceptional labels join zero to 1, 3 or 9.
No rotated list contains any of these unordered pairs.</desc>
<rect width="760" height="372" rx="14" fill="#eff4f1"/>
<path d="M370 20V352" stroke="#bfd3ce" stroke-width="1.5"/>
<g font-family="system-ui,sans-serif" text-anchor="middle" fill="#163144">''']


def label(x, y, t, size=18, col=ink, weight=550):
    out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" font-weight="{weight}">{t}</text>')


def line(a, b, color=green, dash=""):
    out.append(f'<line x1="{a[0]}" y1="{a[1]}" x2="{b[0]}" y2="{b[1]}" '
               f'stroke="{color}" stroke-width="4" stroke-dasharray="{dash or "none"}"/>')


def dot(a, n, color, r):
    x, y = a
    out.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>')
    label(x, y+6, n, 18, "white", 650)


label(185, 39, "Four character spaces", 21, ink, 680)
label(565, 39, "Thirteen points", 21, ink, 680)
square = [(97, 256), (97, 106), (273, 106), (273, 256)]
for i in range(3):
    line(square[i], square[i+1])
line(square[3], square[0], gold, "8 6")
for a, n in zip(square, [4, 6, 7, 5]):
    dot(a, n, ink, 21)
label(185, 87, "star 1", 17, green)
label(56, 186, "star 2", 17, green)
label(315, 186, "star 2", 17, green)
label(185, 284, "star 1", 17, gold)
label(185, 342, "Three edges force the fourth.", 17)
points = [(round(565+115*sin(2*pi*i/13)), round(181-115*cos(2*pi*i/13))) for i in range(13)]
for i in (1, 3, 9):
    line(points[0], points[i], gold)
for i, a in enumerate(points):
    dot(a, i, gold if i in (0, 1, 3, 9) else ink, 17)
label(565, 342, "Each pair occurs at just one turn.", 17)
out.append("</g></svg>")
path = Path(__file__).resolve().parents[2] / "Papers/figures/star-square.svg"
path.write_text("\n".join(out)+"\n")
