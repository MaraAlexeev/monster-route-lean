# SPDX-License-Identifier: Apache-2.0
"""Diagram for the two-line proof in OneEdge.md."""
from pathlib import Path

ink, green, rust = "#173449", "#09685b", "#993a19"
out = ['''<svg xmlns="http://www.w3.org/2000/svg" width="784" height="346"
viewBox="0 0 784 346" role="img" aria-labelledby="title desc">
<title id="title">One edge and two unequal signs</title>
<desc id="desc">Lines D and H meet at 1. A move calculated on D carries a vector
from A to B. The star calculated on H commutes with the move, but the eight case
would give sign plus at A and minus at B.</desc>
<rect width="784" height="346" rx="14" fill="#f1f6f4"/>
<path d="M344 24V322" stroke="#b8cdc8" stroke-width="1.5"/>
<g font-family="system-ui,sans-serif" text-anchor="middle">''']


def text(x, y, s, size=17, color=ink, weight=520):
    out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
               f'font-weight="{weight}">{s}</text>')


def node(x, y, s, color, radius=17):
    out.append(f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{color}"/>')
    text(x, y+6, s, 18, "white", 650)


text(171, 37, "Two lines meet at 1", 20, ink, 670)
text(562, 37, "If eight directions were fixed", 20, ink, 670)
out.extend([f'<path d="M43 147H299" stroke="{green}" stroke-width="4"/>',
            f'<path d="M130 69V269" stroke="{rust}" stroke-width="4"/>'])
for x, j in [(49, 0), (206, 3), (285, 9)]:
    node(x, 147, j, green)
for y, j in [(79, 11), (209, 7), (264, 12)]:
    node(130, y, j, rust)
node(130, 147, 1, ink, 20)
text(243, 118, "D", 18, green, 700)
text(98, 217, "H", 18, rust, 700)
text(171, 318, "Omit 1 to form the star on H.", 16)
text(562, 91, "Move along an edge of a cube", 17, green, 620)
out.append(f'<path d="M455 145H664 M650 134L664 145L650 156" fill="none" '
           f'stroke="{green}" stroke-width="4" stroke-linecap="round" stroke-linejoin="round"/>')
for x, name, sign, col, num in [(421, "A", "+", green, "53,442"), (702, "B", "−", rust, "59,568")]:
    node(x, 145, name, ink, 24)
    text(x, 196, num, 17)
    text(x, 263, sign, 44, col, 650)
text(562, 254, "Star on H", 17, ink, 620)
text(562, 318, "Commuting requires equal signs.", 17, ink, 620)
out.append("</g></svg>")
target = Path(__file__).resolve().parents[2] / "Papers/figures/crossing-sign.svg"
target.write_text("\n".join(out)+"\n")
