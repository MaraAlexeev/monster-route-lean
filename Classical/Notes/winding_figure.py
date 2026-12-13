"""Rebuild the shifted-circle branch plot. Uses only the standard library."""
from math import sqrt
from pathlib import Path

ink, grey, grid = "#132f42", "#456175", "#d7e1e5"
colors = {2: "#006f6c", 3: "#345ba4", 6: "#b63d24"}
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="506" viewBox="0 0 960 506" role="img" aria-labelledby="title desc">',
       '<title id="title">Two positive energy minima and a crossing</title>',
       '<desc id="desc">Winding one, at the momentum of the twisted ground state. The inversion and order-three curves stay positive. Their order-six product reaches zero at the self-dual radius.</desc>',
       '<rect width="960" height="506" rx="12" fill="#fcfbf7"/>',
       '<g font-family="Helvetica Neue, Arial, sans-serif">']


def txt(x, y, words, size=16, weight=400, color=ink, align="start"):
    svg.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="{weight}" text-anchor="{align}">{words}</text>')


def line(x, y, xx, yy, c=grid, width=1, extra=""):
    svg.append(f'<path d="M{x} {y} L{xx} {yy}" stroke="{c}" stroke-width="{width}" {extra}/>')


def xy(t, e):
    return 305 + 185*t, 399 - 158*e


def branch(n, t):
    v = 2**t
    return xy(t, abs(v + (-1 if n == 6 else 1)/v)/sqrt(2*n))


txt(40, 44, "One wrapped string, three boundary conditions", 26, 700)
txt(40, 74, "Each curve follows the momentum of the twisted ground state as the radius changes.", 17, 400, grey)
txt(40, 113, "Excitation energy", 15, 600, grey)
for i in range(4):
    y = xy(0, i/2)[1]
    txt(66, y+5, f"{i/2:g}", 15, 400, grey, "end")
    line(78, y, 532, y, grey if not i else grid)
for t, label in [(-1, "½"), (0, "1"), (1, "2")]:
    x = xy(t, 0)[0]
    line(x, 128, x, 398, grey if t == 0 else grid, 1, 'stroke-dasharray="4 5"')
    txt(x, 427, label, 17, 500, ink, "middle")
txt(305, 461, "Radius relative to the self-dual radius", 16, 500, ink, "middle")
txt(305, 484, "Logarithmic scale", 14, 400, grey, "middle")
for n, y, head, sub in [(2, 156, "Order 2   ·   inversion", "Minimum 1  at momentum +1"),
                        (3, 241, "Order 3   ·   lattice rotation", "Minimum √(2/3)  at momentum +1"),
                        (6, 326, "Order 6   ·   product", "Zero at momentum −1")]:
    c = colors[n]
    pts = [branch(n, i/100) for i in range(-122, 123)]
    path = ' '.join(f'{x:.2f},{v:.2f}' for x,v in pts)
    svg.append(f'<polyline points="{path}" fill="none" stroke="{c}" stroke-width="4" stroke-linejoin="round" stroke-linecap="round"/>')
    x, v = branch(n, 0)
    svg.append(f'<circle cx="{x}" cy="{v:.3f}" r="6" stroke="white" stroke-width="2" fill="{c}"/>')
    line(571, y-6, 604, y-6, c, 4)
    txt(619, y, head, 19, 700, c)
    txt(619, y+28, sub, 16, 400, ink)
txt(571, 417, "At the zero, an extra current generates", 17, 500)
txt(571, 442, "the reflection relating the two", 17, 500)
txt(571, 467, "Moonshine constructions.", 17, 500)
svg.append("</g></svg>")
Path(__file__).with_name("winding.svg").write_text("\n".join(svg) + "\n")
