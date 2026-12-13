# SPDX-License-Identifier: Apache-2.0
"""Build the two classical guides from their GitHub reading copies."""
import base64
import html
import platform
import re
import shutil
import subprocess
import tempfile
import sys
from pathlib import Path
from urllib.parse import urlsplit, urljoin
from xml.etree import ElementTree

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESEARCH = sys.argv[1:] == ['--research']
SOURCE = ROOT / 'Classical' / ('Discoveries.md' if RESEARCH else 'FirstSymmetry.md')
DEST = ROOT / 'docs' / ('research.html' if RESEARCH else 'symmetry.html')
REPO = 'https://github.com/MaraAlexeev/monster-route-lean'
BASE = REPO + '/blob/main/Classical/'

def slug(label):
    return re.sub(r'[^\w -]', '', label.lower()).replace(' ', '-')

def target(link):
    url = urlsplit(link)
    if url.scheme:
        assert url.scheme == 'https', link
        return link
    path = (SOURCE.parent / url.path).resolve() if url.path else SOURCE
    path.relative_to(ROOT)
    assert path.is_file(), link
    if url.fragment and path.suffix == '.md':
        contents = path.read_text(encoding='utf-8')
        headings = {slug(h) for h in re.findall(r'^#+ (.+)$', contents, re.M)}
        assert url.fragment in headings or f'id="{url.fragment}"' in contents, link
    return urljoin(BASE, link) if url.path else link

def embed(m):
    path = m[2]
    target(path)
    assert path.endswith('.svg')
    svg = (SOURCE.parent / path).read_bytes()
    w,h = ElementTree.fromstring(svg).get('viewBox').split()[-2:]
    data = base64.b64encode(svg).decode()
    return f'<figure><img alt="{html.escape(m[1])}" src="data:image/svg+xml;base64,{data}" width="{w}" height="{h}"></figure>'

def convert(md):
    arch = {'arm64': 'aarch64'}.get(platform.machine(), platform.machine())
    pandoc = shutil.which('pandoc') or f'/Applications/quarto/bin/tools/{arch}/pandoc'
    with tempfile.TemporaryDirectory() as directory:
        inp = Path(directory) / 'guide.md'
        out = inp.with_suffix('.html')
        inp.write_text(md, encoding='utf-8')
        subprocess.run([pandoc, str(inp), '-f', 'markdown+gfm_auto_identifiers',
                        '-t', 'html5', '--mathml', '--wrap=none', '--syntax-highlighting=none',
                        '--fail-if-warnings', '-o', str(out)], check=True)
        return out.read_text(encoding='utf-8')

def build():
    md = SOURCE.read_text(encoding='utf-8')
    title, status, links, md = md.split('\n\n', 3)
    assert links.startswith('[Read on GitHub Pages]')
    title = html.escape(title.removeprefix('# '))
    date = html.escape(status.split(' · ')[0].strip('*'))
    md = re.sub(r'!\[([^]]+)\]\(([^)]+)\)', embed, md)
    md = re.sub(r'\]\(([^)]+)\)', lambda m: '](' + target(m[1]) + ')', md)
    # A single source uses GitHub's protected inline math and fenced displays.
    tick = chr(96)
    md = re.sub(r'\$'+tick+r'([^$]+?)'+tick+r'\$', r'$\1$', md)
    md = re.sub(tick*3 + r'math\n(.*?)\n' + tick*3, r'$$\n\1\n$$', md, flags=re.S)
    expected = [eq.strip() for eq in re.findall(r'\$\$(.*?)\$\$', md, re.S)]
    expected_inline = re.findall(r'\$([^$\n]+)\$', md)
    body = convert(md)
    displayed, inline = [], []
    for eq in re.findall(r'<math\b.*?</math>', body, re.S):
        node = ElementTree.fromstring(eq)
        tex = node.find('.//{*}annotation').text.strip()
        (displayed if node.get('display') == 'block' else inline).append(tex)
    assert displayed == expected and inline == expected_inline, 'Equations differ from the reading copy'
    body = re.sub(r'(<math display="block".*?</math>)', r'<div class="formula" tabindex="0">\1</div>', body, flags=re.S)
    body = re.sub(r'<p>\s*(<div class="formula".*?</div>)\s*</p>', r'\1', body, flags=re.S)
    headings = re.findall(r'<h2 id="([^"]+)">([^<]+)</h2>', body)
    assert headings and len(headings) == md.count('\n## ')
    contents = ''.join(f'<li><a href="#{key}">{title}</a></li>' for key, title in headings)
    intro, rest = body.split('<h2 ', 1)
    style = (HERE / 'symmetry.css').read_text(encoding='utf-8')
    journal = 'Research guide' if RESEARCH else 'Classical research for review'
    sibling = ('symmetry.html','The first symmetry') if RESEARCH else ('research.html','Research guide')
    page = f'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="referrer" content="no-referrer">
<title>{title} · The route to the Monster</title>
<meta name="description" content="Why would a multiplication table have the Monster as its symmetry group? Proposed classical arguments, counterexamples, and questions for human review.">
<style>{style}</style></head>
<body id="top"><a class="skip" href="#summary">Jump to summary</a>
<header><a href="https://maraalexeev.github.io/monster-route-lean/">The route to the Monster</a>
<a href="{sibling[0]}">{sibling[1]}</a><a href="{BASE}{SOURCE.name}">GitHub reading copy ↗</a></header>
<div class="grid">
<aside><nav aria-label="Sections"><details open id="toc"><summary>In this guide</summary>
<a href="#summary">Summary</a><ol>{contents}</ol></details>
<a class="index" href="{BASE}README.md">Mathematical notes ↗</a></nav></aside>
<main id="summary">
<div class="kicker">{journal} · {date}</div>
<h1>{title}</h1>
<section aria-label="Summary">{intro}</section>
<h2 {rest}
</main></div>
<footer><a href="#top">Back to the beginning ↑</a><a href="{REPO}">GitHub repository</a></footer>
<script>
document.querySelectorAll('main figure').forEach(figure => {{
  const image=figure.querySelector('img');
  if(!image) return;
  const frame=document.createElement('div');
  frame.className='figure-frame';
  image.replaceWith(frame);
  frame.append(image);
  const toggle=document.createElement('button');
  toggle.type='button';
  toggle.className='zoom';
  toggle.setAttribute('aria-pressed','false');
  toggle.textContent='Enlarge figure';
  toggle.onclick=()=>{{
    const wide=frame.classList.toggle('wide');
    toggle.setAttribute('aria-pressed',String(wide));
    toggle.textContent=wide ? 'Fit to page' : 'Enlarge figure';
    if(wide) frame.tabIndex=0;
    else frame.removeAttribute('tabindex');
  }};
  figure.append(toggle);
}});
const menu=document.getElementById('toc');
const small=matchMedia('(max-width: 920px)');
if (small.matches) menu.open=false;
menu.addEventListener('click', ev => {{
  if (small.matches && ev.target.closest('a')) menu.open=false;
}});
const links=[...menu.querySelectorAll('a')];
const chapters=links.map(a=>document.getElementById(a.hash.slice(1)));
function mark() {{
  let current=0;
  chapters.forEach((c,i)=>{{if(c.getBoundingClientRect().top<innerHeight*.27) current=i;}});
  if (innerHeight + scrollY >= document.documentElement.scrollHeight-3) current=links.length-1;
  links.forEach((a,i)=>i===current ? a.setAttribute('aria-current','location') : a.removeAttribute('aria-current'));
}}
addEventListener('scroll',mark,{{passive:true}});
addEventListener('resize',mark);
mark();
</script></body></html>
'''
    ids = re.findall(r' id="([^"]+)"', page)
    assert len(set(ids)) == len(ids)
    assert set(re.findall('href="#([^"]+)"', page)) <= set(ids)
    assert '<img alt=' in page and '$' not in body
    DEST.write_text(page, encoding='utf-8')
    print(f'{len(headings)} sections, {len(inline)} inline and {len(displayed)} displayed equations, {body.count("href=")} links in guide')

if __name__ == '__main__':
    build()
