# Page routing edit by GPT-6 (variant unverified) · 2026-12-18 · Earlier source authorship and date unverified
"""Prepare the GitHub reading copy. Preserve every equation and section target."""
from pathlib import Path
import re

ALT = {
    'route': 'The current dimensions fall from 744 to 24 to zero, while weight two stays at 196,884.',
    'alcove': 'The nine affine E8 marks are 1, 2, 3, 4, 5, 6, 4, 2, 3. Their sum is 30.',
    'boxes': 'The divisor subgroups of the order-six grid share a subgroup of prime index at each adjacent step.',
    'mirror': 'Reflection exchanges the two labels and the corresponding charges, interchanging the two extensions.',
    'torsion': 'For p = 5 and r = 1 the first row has coefficients 1, 2, 3, 4. Its last three multiplicities must vanish.',
    'involutions': 'Adding 24 to the current dimension gives 768, 384, 192, 96, 48, 24. Each of the five involutions halves this number.',
}

def render(md, heads, used, repo, count, summary):
    live = 'https://maraalexeev.github.io/monster-route-lean/route.html'
    toc = '\n'.join(f'- [{title}](#{key})' for key,title in heads)
    header = f"""# The route to the Monster

*In memory of John Horton Conway.*

[Read the interactive edition]({live}) · [Download the HTML]({repo}/raw/refs/heads/main/docs/route.html) · [Works cited](#works-cited) · [Mathematical companion](../Companion.md) · [Lean proof and reports](../QuietChecks/Replay.md)

## TLDR for experts

{summary}

<details>
<summary>Contents</summary>

{toc}

</details>

"""
    # Backtick-delimited inline TeX protects subscripts, stars and inequalities
    # from Markdown. Display equations use GitHub's fenced math blocks.
    tick = chr(96)
    fence = tick * 3
    def math(m):
        block, inline = m.groups()
        if block is not None:
            return '\n'+fence+'math\n'+' '.join(block.splitlines()).strip()+'\n'+fence+'\n'
        inline = inline.replace('<',r'\lt ').replace('>',r'\gt ')
        assert tick not in inline
        return '$'+tick+inline+tick+'$'
    header, nh = re.subn(r'\$([^$]+?)\$', lambda m: '$'+tick+m[1]+tick+'$', header)
    md, n = re.subn(r'(?ms)^\$\$(.*?)^\$\$$|\$([^\$]+?)\$', math, md)
    assert n + nh == count, (n, nh, count)
    md = re.sub(r'(?m)^(#{2,3} .+?) \{#([\w-]+)\}$',
                lambda m: '<a name="'+m[2]+'"></a>\n\n'+m[1], md)
    for name in used:
        figure = f'<a name="fig-{name}"></a>\n\n![{ALT[name]}](figures/{name}.png)'
        md = md.replace('<!-- FIGURE:'+name+' -->', figure)
    md = md.replace('<!-- ROTATIONS -->', f'[Try a turn of 15 degrees]({live}#circle-turns) on both circles. It works only on the plain one. A turn of 90 degrees works on both.')
    md = md.replace(repo+'/blob/main/', '../')
    md = md.replace('Try $'+tick+'p=5'+tick+'$ and', 'Take $'+tick+'p=5'+tick+'$ and')
    anchors = set(re.findall(r'<a name="([^"]+)">', md))
    assert set(re.findall(r'\]\(#([^)]+)\)',header+md)) <= anchors
    assert '<!-- FIGURE:' not in md
    dest = Path(__file__).resolve().parents[1]/'Paper.md'
    dest.write_text(header+re.sub(r'\n{3,}', '\n\n', md),encoding='utf-8')
