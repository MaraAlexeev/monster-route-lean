# SPDX-License-Identifier: Apache-2.0
# Original AI build script · Model unknown · Created 2026-12-15 · Rotating line added 2026-12-16 by GPT-6.3 Astra · Last updated 2026-12-17 by GPT-6.3 Astra (SET diagrams)
"""Render the research papers to static, standalone MathML pages with Pandoc 3."""
import base64
from html import escape, unescape
from pathlib import Path
import os, platform, re, shutil, subprocess
from urllib.parse import urlsplit

here = Path(__file__).resolve().parent
root = here.parents[1]
out = root / "docs"
arch = {"arm64":"aarch64"}.get(platform.machine(),platform.machine())
pandoc = os.getenv("PANDOC") or shutil.which("pandoc") or f"/Applications/quarto/bin/tools/{arch}/pandoc"
repo = "https://github.com/MaraAlexeev/monster-route-lean/blob/main/"
prefix = repo+"Classical/Papers/"
chapters = [
    ("README","papers","Research papers","Contents"),
    ("TwoEnergies","two-energies","Two energies and 496 axes","First symmetry"),
    ("Genus20","genus-20","Genus twenty","Algebraic geometry"),
    ("PhysicalAction","primary-actions","Actions on higher weights","Vertex algebras"),
    ("GlobalMaximum","global-maximum","A global bound on the cubic","Optimization"),
    ("Antipodal","antipodal","Optimal paths on a sphere","Optimization"),
    ("Frames","frames","Twenty-four directions","Geometry of multiplication"),
    ("Commuting","commuting","Commuting operators","Decomposition"),
    ("SingularSquares","singular-squares","The determinant test","First symmetry"),
    ("CommutatorBound","commutator-bound","A sharp commutator bound","Decomposition"),
    ("Tricritical","tricritical","From tricritical to Ising","Vertex algebras"),
    ("ThreeEnergies","three-energies","Three interior energies","Spectral arithmetic"),
    ("PottsFromTraces","potts","From Potts to rotations","First symmetry"),
    ("Capacity","capacity","Why 196,883?","Vertex algebras"),
    ("FourModes","four-casimirs","Four Casimirs","Vertex algebras"),
    ("Quadrics","quadrics","A projective model","Geometry of multiplication"),
    ("Positivity","positivity","Positivity from weight two","Vertex algebras"),
    ("Recursion","recursion","Testing a multiplication table","Vertex algebras"),
    ("Jacobi","jacobi","The cubic Jacobi relations","Geometry of multiplication"),
    ("Separation","separation","How far apart?","Geometry of multiplication"),
    ("ThroughFive","through-five","Consistency through weight five","Vertex algebras"),
    ("ThroughSix","through-six","Consistency through eight","Vertex algebras"),
    ("Crayon","crayon","Three sign changes","Finite groups"),
    ("TwoMoves","thirteen","Thirteen points and fifteen primes","Finite groups"),
    ("Flag","from-the-plane","Two moves from thirteen points","Finite groups"),
]
files = {x[0]+'.md': x[1]+'.html' for x in chapters}
def link(m):
    url = unescape(m[1])
    p = urlsplit(url)
    if p.scheme or not p.path:
        return m[0]
    if p.path in files and not p.fragment:
        return 'href="'+files[p.path]+'"'
    path = (here / p.path).resolve()
    if not path.is_file():
        raise ValueError(url)
    return 'href="'+repo+str(path.relative_to(root))+('#'+p.fragment if p.fragment else '')+'"'

def image(m):
    data = (here / m[1]).read_bytes()
    return 'src="data:image/svg+xml;base64,'+base64.b64encode(data).decode()+'"'

def render(i, item):
    key,slug,short,field = item
    source = (here/(key+'.md')).read_text()
    title = escape(source.splitlines()[0][2:])
    # Preserve public fragments when reorganizing the plane article.
    # Its explicit anchors work in the GitHub reading copy as well.
    if key == "Flag":
        source = re.sub(r'^<a id="([\w-]+)"></a>\n\n(#{2,3} .+)$',
                        r'\2 {#\1}', source, flags=re.M)
    source = re.sub(r'\\tag\{([^}]+)\}',r'\\qquad(\\text{\1})',source)
    source = re.sub(r'\\(lt|gt)\b',lambda m:'<' if m[1]=='lt' else '>',source)
    source = re.sub(r'^## (\d+)\. (.+)$',lambda m:m[0]+' {#'+m[1]+'-'+re.sub('[^a-z0-9]+','-',m[2].lower()).strip('-')+'}',source,flags=re.M)
    html = subprocess.run([pandoc,'-f','markdown-implicit_figures-raw_tex-smart+tex_math_dollars','-t','html5','--mathml','--wrap=none','--fail-if-warnings'],input=source,text=True,check=True,stdout=subprocess.PIPE).stdout
    html = re.sub(r'href="([^"]+)"',link,html)
    if key=="Flag":
        html, number=re.subn(r'<p><img src="figures/plane-y.svg" [^>]*></p>', '<div id="plane-y"></div>',html)
        assert number==1
        src=root/'Classical'/'Calculations'/'Plane'
        # Static SVG plates remain readable in the source, downloads and print.
        set_parts=(src/'SetLoop'/'figures.html').read_text().split('<!-- PART ')
        plates={}
        for part in set_parts[1:]:
            name,body=part.split(' -->',1)
            plates[name]=body.strip()
        for name in ('loop','beads','seven'):
            file='set-'+name+'.svg'
            plate=plates[name].replace('@@SVG@@',(here/'figures'/file).read_text())
            if name=='seven':
                plate+='\n'+plates['script']
            html, number=re.subn(r'<p><img src="figures/'+re.escape(file)+r'" [^>]*></p>',lambda _:plate,html)
            assert number==1, file
        ring=(src/'rotate-line.html').read_text().replace('@@LINE@@',(here/'figures'/'six-gaps.svg').read_text())
        html, number=re.subn(r'<p><img src="figures/six-gaps.svg" [^>]*></p>', lambda _:ring, html)
        assert number==1
        html=html.replace("https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y","#plane-y")
    html = re.sub(r'src="(figures/[^"]+)"',image,html)
    html = re.sub(r'(<math display="block".*?</math>)',r'<span class="display">\1</span>',html,flags=re.S)
    html = re.sub(r'(<table>.*?</table>)',r'<div class="grid">\1</div>',html,flags=re.S)
    ids = set(re.findall(r' id="([^"]+)"',html))
    for x in re.findall(r'href="#([^"]+)"',html):
        assert x in ids,(key,x)
    menu = ''.join(f'<a href="{dest}.html"'+(' aria-current="page"' if j==i else '')+f'><small>{j:02}</small> {escape(label)}</a>' for j,(_,dest,label,_) in enumerate(chapters))
    sections = ''.join(f'<a href="#{sid}">{txt}</a>' for sid,txt in re.findall(r'<h2 id="([^"]+)">(.+?)</h2>',html))
    following = chapters[(i+1)%len(chapters)]
    css = (here/'reader.css').read_text()
    page = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>{title} · The route to the Monster</title>
<style>{css}</style></head>
<body><a class="skip" href="#article">Skip to article</a>
<header><a href="index.html">The route to the Monster</a><a href="{prefix}{key}.md">Read on GitHub ↗</a></header>
<main><nav aria-label="Papers and sections"><details open id="library"><summary>Research papers</summary>{menu}</details>
<details open id="sections"><summary>On this page</summary>{sections}</details></nav>
<article id="article"><div class="topic">{i:02} &nbsp; / &nbsp; {field}</div>
{html}
<footer><a href="papers.html">All papers</a><a href="{following[1]}.html">{following[2]} →</a></footer>
<p class="lic"><a href="{repo}LICENSING.md">CC BY 4.0 · Code under Apache 2.0</a></p></article></main>
<script>if (matchMedia('(max-width: 940px)').matches) for(const d of document.querySelectorAll('nav details')) d.open=false;
document.querySelector('nav a[aria-current]')?.scrollIntoView({{block:'nearest'}});</script></body></html>
"""
    if key=="Flag":
        src=root/'Classical'/'Calculations'/'Plane'
        # Show the article outline before the long paper catalogue.
        page=page.replace('<details open id="library">','<details id="library">')
        page=re.sub(r'(<details id="library">.*?</details>)\s*(<details open id="sections">.*?</details>)',
                    r'\2\n\1',page,flags=re.S)
        marker='<p><a href="https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane">Calculate in the browser</a></p>'
        assert page.count(marker)==1
        diagram=(src/'diagram.html').read_text().replace('@@Y@@',(here/'figures'/'plane-y.svg').read_text())
        page=page.replace('<div id="plane-y"></div>',diagram)
        calculator=(src/'calculator.html').read_text().replace('@@MOVES@@',(src/'moves.js').read_text())
        page=page.replace(marker,calculator).replace('https://maraalexeev.github.io/monster-route-lean/rule-card.html','rule-card.html')
        page=page.replace('https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#','#')
    (out/(slug+'.html')).write_text(page)
    print(key, html.count('<math '), 'equations')

if __name__ == "__main__":
    from rule_card import rule_card
    rule_card(root,out,pandoc)
    for i, item in enumerate(chapters):
        render(i,item)
