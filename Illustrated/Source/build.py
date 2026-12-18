# Page routing edit by GPT-6 (variant unverified) · 2026-12-18 · Earlier source authorship and date unverified
"""Build both reading editions of the illustrated proof from article.md."""
import sys
sys.dont_write_bytecode = True
import base64, html, json, os, re, shutil, subprocess, platform, tempfile
from xml.etree import ElementTree
from html.parser import HTMLParser
from pathlib import Path
from geometry import HERE, MARKS, diagram
import plates, primeplates, involutions

project = HERE.parents[1]
repo = 'https://github.com/MaraAlexeev/monster-route-lean'
assets = {
    'route': ('Weight one in the two-step construction', plates.route),
    'alcove': ('The order bound', plates.alcove),
    'boxes': ('Prime neighbors', primeplates.boxes),
    'mirror': ('Reflection and charge', primeplates.mirror),
    'torsion': ('One row per unit', primeplates.torsion),
    'involutions': ('Five involutions', involutions.involutions),
}
os.chdir(HERE)

def read(name): return Path(name).read_text()
def plain(s):
    s=re.sub(r'<annotation\b.*?</annotation>','',s,flags=re.S)
    return html.escape(html.unescape(re.sub('<[^>]+>','',s)))

md=read('article.md')

# Both papers use the same bibliography. Catch divergent edits and missing
# records even when one link points to a PDF page and another to an abstract.
article, refs = md.split('## Works cited {#works-cited}\n', 1)
short, short_refs = (project/'PaperProof.md').read_text().split('## Works cited\n', 1)
catalogue = refs.split('### Licenses', 1)[0]
assert catalogue.replace(' {#formal-sources}', '') == short_refs.split('### Licenses', 1)[0], 'Synchronize the two bibliographies'
def citations(text):
    return {url.split('#')[0].rstrip('/').replace('arxiv.org/pdf/', 'arxiv.org/abs/')
            for url in re.findall(r'https://(?:arxiv.org|doi.org|dlmf.nist.gov|portal.research.lu.se)/[^)\s]+', text)}
missing_refs = citations(article + short) - citations(catalogue)
assert not missing_refs, ('Missing references', sorted(missing_refs))
assert all(line.strip() != '$' for line in md.splitlines()), 'A display needs two dollar signs on each delimiter line'
arch={'arm64':'aarch64'}.get(platform.machine(),platform.machine())
pandoc=shutil.which('pandoc') or f'/Applications/quarto/bin/tools/{arch}/pandoc'
# Keep the TLDR identical on GitHub and in both editions of the paper.
readme=(project/'README.md').read_text()
summary, end, _=readme.split('## TLDR for experts\n\n',1)[1].partition('<!-- end expert summary -->')
assert end and summary.strip(), 'Missing README expert summary or end marker'
summary=summary.strip().replace('](Illustrated/Paper.md#','](#')
# Use regular files throughout. The Quarto wrapper can truncate streamed output.
with tempfile.TemporaryDirectory() as tmp:
    src=Path(tmp)/'article.md'
    src.write_text(summary+'\n\n<!-- END TLDR -->\n\n'+md)
    def convert(fmt,*opts):
        dest=Path(tmp)/('out.'+fmt)
        subprocess.run([pandoc,str(src),'-f','markdown+raw_html','-t',fmt,*opts,'--fail-if-warnings','-o',str(dest)],check=True)
        return dest.read_text()
    body=convert('html5','--mathml','--wrap=none')
    ast=json.loads(convert('json'))
def equations(node):
    if isinstance(node,list):
        for item in node:yield from equations(item)
    elif isinstance(node,dict):
        if node.get('t')=='Math':yield node['c'][1]
        else:
            for item in node.values():yield from equations(item)
expected=list(equations(ast['blocks']))
actual=[]
for eq in re.findall(r'<math\b.*?</math>',body,flags=re.S):
    root=ElementTree.fromstring(eq)
    actual.append(root.find('.//{*}annotation').text)
assert expected==actual,('Source and rendered equations differ',len(expected),len(actual))
intro,body=body.split('<!-- END TLDR -->')
body=body.lstrip()
body=re.sub(r'<math display="block".*?</math>',lambda m:'<span class="math display">'+m[0]+'</span>',body,flags=re.S)
heads=re.findall(r'<h2 id="([^"]+)">(.*?)</h2>',body,re.S)
requested_headings=re.findall(r'^#{2,3}\s+.+?\s+\{#([^}]+)\}\s*$',md,re.M)
rendered_headings=re.findall(r'<h[23] id="([^"]+)"',body)
assert requested_headings==rendered_headings,('Section headings differ',set(requested_headings)^set(rendered_headings))
assert heads and len(set(k for k,v in heads))==len(heads)
toc=''.join(f'<li><a href="#{k}">{plain(s)}</a></li>' for k,s in heads)
body=re.sub(r'<table\b.*?</table>',lambda m:'<div class="scroll" tabindex="0">'+m[0]+'</div>',body,flags=re.S)
body=body.replace('<!-- ROTATIONS -->',read('rotations.html'))
body=re.sub(r'<p><strong>(808,017,[0-9,]+)</strong></p>',lambda m:'<p class="monster-order"><strong>'+m[1].replace(',',',<wbr>')+'</strong></p>',body)
used=[]
def insert(m):
    name=m[1]
    assert name in assets and name not in used
    used.append(name)
    figure = assets[name][1]()
    if name == 'alcove':
        figure = re.sub(r'<svg\b.*?</svg>', lambda m: '<div class="plot-scroll" tabindex="0" role="region" aria-label="Affine diagram">'+m[0]+'</div>', figure, flags=re.S)
    return figure.replace('<b class="number"></b>', str(len(used)))
body=re.sub(r'<!--\s*FIGURE:(\w+)\s*-->',insert,body)
assert 'FIGURE:' not in body and 'route' in used
def section_menu(m):
    entries=re.findall(r'<h3 id="([^"]+)">(.*?)</h3>',m[2],re.S)
    if len(entries)<3:return m[0]
    links=''.join(f'<li><a href="#{k}">{plain(label)}</a></li>' for k,label in entries)
    menu=f'<details class="subnav"><summary>In this section</summary><ol>{links}</ol></details>'
    return m[1]+menu+m[2]
body=re.sub(r'(<h2 id="[^"]+">.*?</h2>)(.*?)(?=<h2 id="|\Z)',section_menu,body,flags=re.S)
assert used == list(assets)
# Keep the complete terms with the text, figures and scripts in offline copies.
for title, filename in [('Creative Commons Attribution 4.0 International', 'LICENSE-CONTENT.txt'),
                        ('Apache License 2.0', 'LICENSE')]:
    terms = html.escape((project / filename).read_text())
    body += f'<details class="terms"><summary>{title} · full text</summary><pre>\n{terms}</pre></details>'
fig_names={key:entry[0] for key,entry in assets.items()}
guide='<li><a href="#circle-turns">Rotations of a circle</a></li>'+''.join(f'<li><a href="#fig-{k}">{j}. {fig_names[k]}</a></li>' for j,k in enumerate(used,1))
body=re.sub(r'<p>(<strong>(?:Theorem|Proposition|Question|Lemma|Corollary)\b)',r'<p class="result">\1',body)
data=dict(rings=diagram(),marks=MARKS)
art=base64.b64encode(Path('figures/roots.svg').read_bytes()).decode()
orbits=''.join(f'<option value="{i}">Orbit {i+1}</option>' for i in range(8))
label='Illustrated proof · 15 December 2026'
page=f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="referrer" content="no-referrer">
<title>The route to the Monster · {label}</title><style>{read('style.css')}</style></head>
<body id="top"><a class="skip" href="#paper">Skip to the article</a><div id="read-progress" aria-hidden="true"></div>
<div class="wrap"><div class="top"><span>{label}</span><nav><a href="https://maraalexeev.github.io/monster-route-lean/">Thirteen points</a> · <a href="#contents">Contents</a> · <a href="#illustrations">Figures</a></nav></div>
<header class="mast"><div><div class="kicker">Lattices &amp; finite groups</div>
<h1>The route to<br>the <em>Monster</em></h1>
<p class="dedication">In memory of John Horton Conway.</p>
<section class="expert" id="tldr" aria-labelledby="tldr-title"><h2 id="tldr-title">TLDR for experts</h2>
{intro.strip()}</section>
<nav class="start-here" aria-label="More ways to read"><a href="#what-is-the-monster">What is the Monster?</a>
<a href="https://maraalexeev.github.io/monster-route-lean/research.html">Research guide</a>
<a href="https://maraalexeev.github.io/monster-route-lean/weight-two.html">Why weight two?</a>
<a href="https://maraalexeev.github.io/monster-route-lean/symmetry.html">The first symmetry</a></nav></div>
<figure class="cover"><div class="root-art"><img src="data:image/svg+xml;base64,{art}" width="480" height="480" alt="All 240 roots of one E eight system projected onto a Coxeter plane. The roots form eight rings of thirty points."><svg viewBox="0 0 480 480" aria-hidden="true" id="orbit-overlay"></svg></div>
<figcaption><span id="orbit-note" aria-live="polite">All 240 roots · eight orbits of length 30</span>
<div class="controls js"><label>Coxeter orbit <select id="orbit"><option value="-1">All roots</option>{orbits}</select></label></div>
<details><summary>The Coxeter plane projection</summary><p>The points are the roots of one E<sub>8</sub> projected onto a Coxeter plane. A segment joins two roots with inner product one before projection. A Coxeter element rotates each ring through 12 degrees. Each orbit has length 30, the Coxeter number. The proof below derives the order bound for the first orbifold from the fixed Lie algebra.</p></details></figcaption></figure></header>
<div class="layout"><aside id="contents"><nav aria-label="Article"><details open id="toc"><summary>Contents</summary><ol>{toc}</ol></details><details id="illustrations"><summary>Illustrations</summary><ol>{guide}</ol></details><div class="sources"><a href="{repo}/blob/main/Companion.md">Mathematical companion</a><a href="{repo}/releases/tag/lean-proof-v1">Lean proof and download</a><a href="{repo}">GitHub repository</a></div><a class="back" href="#top">Back to the beginning</a></nav></aside>
<main id="paper">{body}</main></div>
<footer class="end">{label}. <a href="#top">Return to the beginning</a> · <a href="#works-cited">Works cited</a> · <a href="#licenses">Licenses</a>.</footer></div>
<script>const DATA={json.dumps(data,separators=(',',':'))};
if(matchMedia('(max-width:960px)').matches)document.getElementById('toc').open=false;
{read('reader.js')}</script></body></html>'''
class Check(HTMLParser):
    def __init__(self):
        super().__init__();self.ids=set();self.targets=set();self.math=0
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if 'id' in a:
            assert a['id'] not in self.ids,('duplicate id',a['id'])
            self.ids.add(a['id'])
        if tag=='a' and a.get('href','').startswith('#'):self.targets.add(a['href'][1:])
        if tag=='math':self.math+=1
        if tag in ('script','img','iframe','link') and any(k in a and a[k].startswith(('http','//')) for k in ('src','href')):
            raise ValueError('Unexpected remote resource')
c=Check();c.feed(page)
missing=c.targets-c.ids
assert not missing, sorted(missing)
assert c.math == len(expected) > 0
for dest in [project/'docs/route.html', HERE.parent/'The-Route-to-the-Monster.html']:
    dest.write_text(page, encoding='utf-8')
from github_paper import render
render(md, heads, used, repo, len(expected), summary)
print(len(heads), 'sections,', c.math, 'equations,', len(used), 'figures')
