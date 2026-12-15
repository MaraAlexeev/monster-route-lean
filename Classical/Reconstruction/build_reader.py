# SPDX-License-Identifier: Apache-2.0
"""Build the reconstruction or --one-direction reader with Pandoc 3."""
from pathlib import Path
from html import escape
import argparse, os, re, subprocess, shutil, platform

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--one-direction',action='store_true')
direction=parser.parse_args().one_direction
folder='OneDirection' if direction else 'Reconstruction'
title_text='One direction and 24 coordinates' if direction else 'Reconstructing the Griess algebra'
os.chdir(Path(__file__).resolve().parent.parent / folder)
arch={'arm64':'aarch64'}.get(platform.machine(),platform.machine())
pandoc=os.environ.get('PANDOC') or shutil.which('pandoc') or f'/Applications/quarto/bin/tools/{arch}/pandoc'
if direction:
    chapters=[
        ('README','The question','Summary'),
        ('FirstPair','From near to exact','The test'),
        ('Gap','The gap above one half','Rigidity'),
        ('PairRoute','Two peaks give 24','Coordinates'),
        ('Forced','The lower bound','Existence')]
    groups={'README':'Read first','FirstPair':'What would suffice','Forced':'What the laws force'}
else:
    groups={'README':'Read first','SeedReview':'From 3 to 24','Coordinates':'From 24 to the table','ThreeReview':'Independent checks'}
    chapters=[
        ('README','The question','Summary'),
        ('ThreeVectors','Three vectors to look for','Starting point'),
        ('Foundations','Trace and positivity lemmas','Preliminaries'),
        ('SeedReview','From three coordinates','Extension'),
        ('Border','Counting ordinary copies','Extension'),
        ('Completion','Constructing the missing block','Extension'),
        ('Coordinates','The 98,280 lines','Geometry'),
        ('Recovery','The products and their signs','Reconstruction'),
        ('ThreeReview','Three coordinates','Review'),
        ('BorderReview','The extension','Review'),
        ('ShellReview','Angles and the lattice','Review'),
        ('SignReview','Signs and uniqueness','Review')]
style='''
:root{--paper:#fffefb;--ink:#132838;--light:#52636f;--fine:#d8e1dd;--green:#006458;--gold:#a66211}
*{box-sizing:border-box}
html{scroll-padding-top:26px}
body{margin:0;color:var(--ink);background:var(--paper);font:19px/1.61 Georgia,serif}
main{display:grid;grid-template-columns:254px minmax(0,810px);gap:5vw;max-width:1250px;margin:0 auto;padding:0 36px 120px}
nav,header,.eyebrow,.back,figcaption,th,summary,figure{font-family:system-ui,sans-serif}
nav{position:sticky;top:0;padding:38px 16px 32px 0;align-self:start;max-height:100vh;overflow:auto;font-size:14px;line-height:1.4}
nav summary{list-style:none;font-weight:700;font-size:15px;margin:0 0 18px}
nav a{display:flex;gap:10px;padding:7px 4px;text-decoration:none;align-items:baseline;color:#324d59;line-height:1.35}
nav a:hover,nav a.selected{background:#e9f2f0;color:var(--green);border-radius:5px}
nav .idx{font:12px ui-monospace,monospace;color:var(--gold);min-width:19px}
nav .g{font-size:11px;text-transform:uppercase;color:#627679;letter-spacing:1.1px;margin-top:18px;font-weight:600;border-top:1px solid var(--fine);padding-top:12px}
section{min-width:0}
article{padding:40px 0;margin-bottom:35px;border-top:1px solid var(--fine)}
article:first-of-type{border-top:none}
.eyebrow,.back{font-size:12px;font-weight:650;letter-spacing:1.25px;color:var(--green);text-transform:uppercase}
h1,h2,h3{font-weight:normal;line-height:1.15;letter-spacing:-.025em;text-wrap:balance;scroll-margin-top:45px}
h1{font-size:42px;margin:14px 0 25px}
#README h1{font-size:clamp(36px,4.4vw,58px);letter-spacing:-.04em}
h2{font-size:33px;margin:1.65em 0 .65em}
h3{font-size:25px;margin:1.5em 0 .7em;color:var(--green)}
p{margin:0 0 1.05em}
#README h1+p{font:14px/1.5 system-ui;color:var(--light)}
#README h1+p strong{font-weight:500}
#README h1+p+p{font-size:1.16em;line-height:1.53}
#README h1+p+p+p{border-left:4px solid #cf943e;padding:13px 18px;background:#fbf4e7}
a{color:var(--green);text-underline-offset:.17em;text-decoration-thickness:1px;overflow-wrap:anywhere}
strong{color:#112e39}
li+li{margin-top:.65em}
.fwrap{display:block;max-width:100%;overflow-x:auto;padding:9px 1px;margin:.5em auto;scrollbar-width:thin}
math{font-family:'STIX Two Math','STIXGeneral','Cambria Math',math}
math[display=block]{min-width:max-content;line-height:1.5}
table{border-collapse:collapse;width:100%;text-align:left;font-size:.93em}
td,th{border-bottom:1px solid var(--fine);padding:8px 12px}
th{font-size:.9em;font-weight:600;background:#eff5f2}
pre{white-space:pre-wrap;background:#edf3ef;padding:14px 18px;overflow:auto;font-size:15px}
figure{display:flex;gap:34px;background:#f0f5f2;padding:25px;margin:30px 0;align-items:center;border:1px solid #dfebe5;border-radius:8px}
.matrix{flex:none;display:grid;grid-template-columns:1fr 7fr;grid-template-rows:1fr 7fr;gap:2px;width:188px;height:188px;background:var(--paper);outline:1px solid #aac1bb}
.matrix div{display:grid;place-items:center;font-size:12px;font-weight:600}
.cell1{background:#e8b766}.cell2{background:#19766a;color:#fff}.matrix div:nth-child(3){writing-mode:vertical-rl;transform:rotate(180deg)}.cell3{background:#cedfdc;color:#123c42}
figcaption{flex:1;font-size:14px;line-height:1.52}
figcaption h3{font-size:20px;margin:0 0 .65em;color:var(--ink);font-weight:620}
figcaption p{margin-bottom:.5em}
figcaption .formula{font-size:17px;font-weight:650;margin-top:10px;display:block}
.ending{display:flex;justify-content:space-between;margin-top:35px;padding-top:18px;gap:15px}
.ending a{font:14px system-ui;text-decoration:none}
.reviewtag{color:var(--gold)}
@media(max-width:930px){
 main{display:block;padding:0 max(5%,17px) 60px}nav{position:relative;max-height:none;padding:18px 0 0}nav summary{list-style:revert;cursor:pointer}
 article{padding-top:15px}html{scroll-padding-top:16px}body{font-size:18px}h1{font-size:36px}h2{font-size:29px}
 math[display=inline]{font-size:.96em}.wideinline{display:inline-block;vertical-align:middle;overflow:auto;max-width:100%;padding-block:3px}.fwrap{font-size:.96em}p,li{overflow-wrap:anywhere}
}
@media(max-width:575px){
 figure{display:grid;justify-items:center;gap:16px;padding:18px}.matrix{width:167px;height:167px}figcaption{width:100%}
 ul,ol{padding-left:1.3em}h3{font-size:23px}
}
@media print{
 nav,.ending{display:none}main{display:block;padding:0}body{font-size:11pt}article{break-before:page;padding:0;border:0}
 article:first-of-type{break-before:auto}h1,#README h1{font-size:26pt}h2{font-size:20pt}
 h1,h2,h3{break-after:avoid}.fwrap,figure{break-inside:avoid;overflow:visible}figure{print-color-adjust:exact}
}
'''
fig='''<figure aria-label="A symmetric 24 by 24 matrix partitioned into three and twenty-one coordinates. The two off-diagonal blocks are transposes and count only once.">
<div class="matrix" aria-hidden="true"><div class="cell1">6</div><div class="cell2">3 × 21</div><div class="cell2">21 × 3</div><div class="cell3">231</div></div>
<figcaption><h3>Where the other 21 coordinates enter</h3>
<p><b style="color:#85510b">6 given entries.</b> A symmetric 3 × 3 block.</p>
<p><b style="color:#006458">63 connecting entries.</b> Each ordinary copy supplies three. The lower rectangle is the transpose of the upper one.</p>
<p><b>231 recovered entries.</b> Multiplying the connecting entries gives the symmetric 21 × 21 block.</p>
<span class="formula">6 + 63 + 231 = 300</span></figcaption></figure>'''
if direction:
    fig='''<figure aria-label="A symmetric matrix of order 24 split after its first coordinate. The off-diagonal block repeats by transposition.">
<div class="matrix" aria-hidden="true"><div class="cell1">1</div><div class="cell2">23</div><div class="cell2">23</div><div class="cell3">276</div></div>
<figcaption><h3>Counting independent entries</h3>
<p>One diagonal entry and 23 neighbors determine the first row and column. Symmetry makes the two green strips identical. The remaining block has 276 independent entries.</p>
<span class="formula">1 + 23 + 276 = 300</span></figcaption></figure>'''
nav=[f'<nav><details open id="toc"><summary>{title_text}</summary>']
body=[]
for i,(key,title,tag) in enumerate(chapters):
    if key in groups:
        nav.append('<div class="g">'+groups[key]+'</div>')
    nav.append(f'<a href="#{key}"><span class="idx">{i:02}</span>{escape(title)}</a>')
    src=Path(key+'.md').read_text()
    tick=chr(96)
    src=src.replace('$'+tick,'$').replace(tick+'$','$')
    src=re.sub(tick*3+r'math\n(.*?)\n'+tick*3,r'$$\n\1\n$$',src,flags=re.S)
    if key=='README':
        src=re.sub(r'\[Read the typeset version\].*?\n\n','',src)
    def fix(m):
        file,anchor=m[1],m[2] or ''
        if anchor:
            anchor='-'+re.sub(r'^#(?:\d+-)?','',anchor)
        return '](#'+file+anchor+')'
    src=re.sub(r'\]\(([A-Za-z]+)\.md(#[a-z0-9-]+)?\)',fix,src)
    for f in Path('.').glob('*.py'):
        f=f.name
        src=src.replace(']('+f+')','](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/'+folder+'/'+f+')')
    src=src.replace(r'\tag{',r'\qquad\text{(')
    src=re.sub(r'\\text\{\((\d+)\}',r'\\text{(\1)}',src)
    # Markdown tables use the pipe character for columns.
    if direction:
        src=src.replace(r'\lt ', '<').replace(r'\gt ', '>')
    html=subprocess.run([pandoc,'-f','markdown-smart','-t','html5','--mathml','--syntax-highlighting=none','--fail-if-warnings','--wrap=none'],
                        text=True,input=src,capture_output=True)
    if html.returncode: raise ValueError(html.stderr)
    fragment=html.stdout
    fragment=re.sub(r' id="([^"]+)"',lambda m:' id="'+key+'-'+m[1]+'"',fragment)
    fragment=re.sub(r'(<math display="block".*?</math>|<table.*?</table>)',r'<span class="fwrap">\1</span>',fragment,flags=re.S)
    def widen(m):
        tex=re.search(r'<annotation[^>]*>(.*?)</annotation>',m[0])
        if not tex or len(tex[1])<36:
            return m[0]
        return '<span class="wideinline">'+m[0]+'</span>'
    fragment=re.sub(r'<math display="inline".*?</math>',widen,fragment)
    fragment=fragment.replace('<span class="fwrap"><table','<div class="fwrap"><table').replace('</table></span>','</table></div>')
    if key=='README':
        slot='<p>Together these entries' if direction else '<h2 id="README-what-the-argument-assumes">'
        fragment=fragment.replace(slot,fig+slot,1)
        assert fig in fragment
    label=('00   /   One direction' if direction else '00   /   Reconstruction') if i==0 else f'{i:02}   /   {tag}'
    extras='<a href="#README">↑ Summary</a>'
    if i<len(chapters)-1: extras+=f'<a href="#{chapters[i+1][0]}">{escape(chapters[i+1][1])} →</a>'
    body.append(f'<article id="{key}"><div class="eyebrow">{label}</div>{fragment}<div class="ending">{extras}</div></article>')
nav.append('<div class="g">Project</div><a href="https://maraalexeev.github.io/monster-route-lean/research.html">Research guide</a><a href="https://github.com/MaraAlexeev/monster-route-lean/tree/main/Classical/'+folder+'">Proofs and code on GitHub</a></details></nav>')
script='''const toc=document.getElementById('toc'),narrow=matchMedia('(max-width:930px)');
function resize(){toc.open=!narrow.matches}
resize();narrow.addEventListener('change',resize);
toc.addEventListener('click',ev=>{if(narrow.matches&&ev.target.closest('a'))toc.open=false});
const panels=Array.from(document.querySelectorAll('article')),links=Array.from(toc.querySelectorAll('a[href^="#"]'));
function mark(){let active=0;panels.forEach((v,i)=>{if(v.getBoundingClientRect().top<140)active=i});links.forEach((link,i)=>link.classList.toggle('selected',i===active))}
addEventListener('scroll',mark,{passive:true});mark()'''
txt='<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="referrer" content="no-referrer"><title>'+title_text+' | Research draft</title><style>'+style+'</style></head><body><main>'+''.join(nav)+'<section>'+''.join(body)+'</section></main><script>'+script+'</script></body></html>'
ids=re.findall(r' id="(.*?)"',txt)
assert len(ids)==len(set(ids))
broken=set(re.findall(r'href="#([^"]+)"',txt))-set(ids)
assert not broken,broken
assert not re.search(r'[\w.-]+@[a-zA-Z0-9-]+\.\w+|/Users/|/private/tmp/',txt)
out=Path('../../docs') / ('one-direction.html' if direction else 'reconstruction.html')
out.write_text(txt,encoding='utf-8')
print(len(ids),'anchors,',txt.count('<math '),'formulas,',len(chapters),'chapters. All internal links resolve.')
