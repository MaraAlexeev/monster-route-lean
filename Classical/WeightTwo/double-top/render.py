"""Build offline HTML with Pandoc via Quarto. All mathematical checks use only Python."""
from pathlib import Path
import html,re,subprocess,tempfile,zipfile
root=Path(__file__).resolve().parent
def read(name):
    return (root/name).read_text()
items=[('Start','Why weight two?'),('Preliminaries','The two states'),('Pairing','Exchange of two copies'),('WeightFiveReferee','The weight-five identity'),('Bridge','The two genus bounds'),('Anchor','Weight two at genus 14'),('Local','A sharp local test'),('Global','The finite reduction'),('GenusReferee','Original genus-14 audit'),('AnchorReferee','Stronger genus-14 audit'),('TranspositionReferee','Exchange audit'),('LocalAudit','Local audit'),('GlobalReferee','Global audit'),('Free','Earlier genus-14 proof'),('Coincidence','Lattice comparison'),('Higher','Detecting shortest lines')]
buttons=''.join(f'<button type="button" data-pair="{j}" aria-pressed="{str(j==2).lower()}">{j}</button>' for j in range(2,6))
demo=f'''<figure class="trace" id="exchange"><div class="phead" role="group" aria-label="Select a total energy"><span>Total energy</span>{buttons}</div>
<div aria-live="polite" aria-atomic="true"><div class="stats"><div><small>Antisymmetric states</small><span id="in">196,884</span></div><div id="arrow">≠</div><div><small id="tag">Original weight 1</small><span id="out">0</span></div></div>
<div class="pform">Applying Q twice multiplies each state by <span id="square">2 − 2 = 0</span></div>
<p id="explain">At energy two all 196,884 antisymmetric states are unpaired.</p></div></figure>'''
repo=root.parents[2]
web='https://github.com/MaraAlexeev/monster-route-lean/'
base=web+'blob/main/'
site='https://maraalexeev.github.io/monster-route-lean/'
pages=repo/'docs'
def render(k):
    source_path=root/(k+'.md')
    if not source_path.is_file():
        source_path=root.parent/'free-points'/(k+'.md')
    s=source_path.read_text()
    s=s.replace(r'\nolimits','').replace(r'\rm single',r'\mathrm{single}').replace(r'\rm int',r'\mathrm{int}').replace(r'\rm half',r'\mathrm{half}')
    s=s.replace('In the preceding calculation','In the lattice calculation')
    def sub(m):
        url=m[1]
        if url.startswith('https:'):return m[0]
        filename,mark,frag=url.partition('#')
        target=(source_path.parent/filename).resolve()
        assert target.is_file(),url
        if target.suffix=='.md' and target.stem in dict(items):
            return '](#'+target.stem+('-'+frag if mark else '')+')'
        return ']('+base+target.relative_to(repo).as_posix()+mark+frag+')'
    s=re.sub(r'\]\(([^)]+)\)',sub,s)
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'section.html'
        source=Path(tmp)/'source.md'
        source.write_text(s)
        subprocess.run(['quarto','pandoc','-f','markdown+gfm_auto_identifiers','-t','html5','--mathml','--wrap=none','--fail-if-warnings','-o',str(path),str(source)],check=True)
        result=path.read_text()
        assert result.startswith('<h1') and result.endswith('\n'), k
    result=re.sub('id="([^"]+)"',lambda m:'id="'+k+'-'+m[1]+'"',result)
    result=re.sub(r'<(/?)h([1-5])\b',lambda m:'<'+m[1]+'h'+str(int(m[2])+1),result)
    if k=='Start':
        result=result.replace('<h2 ','<h1 ',1).replace('</h2>','</h1>',1)
    result=re.sub('<table([^>]*)>',r'<div class="table" tabindex="0"><table\1>',result).replace('</table>','</table></div>')
    result=re.sub(r'(<math display="block".*?</math>)',r'<span class="formula" tabindex="0">\1</span>',result,flags=re.S)
    assert result.count('<math ')==s.count('$')//2-s.count('$$')//2, k
    assert result.count('class="formula"')==result.count('<math display="block"')
    return result.replace('<!-- PAIRFIGURE -->',demo)

style=(repo/'Illustrated/Source/symmetry.css').read_text()+read('layout.css')
doc=f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<title>Why weight two? · The route to the Monster</title>
<meta name="description" content="An exchange symmetry in two copies, a two-state test for Moonshine, and the genus-14 rank calculation. Classical arguments for expert review.">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="referrer" content="no-referrer"><style>{style}</style></head>
<body><a class="skip" href="#Start">Skip to the argument</a>
<header><a href="{site}">The route to the Monster</a><a href="{site}research.html">Research guide</a>
<a href="{base}Classical/WeightTwo/README.md">Proofs on GitHub ↗</a></header>
<div class="grid"><aside><nav aria-label="Chapter navigation">
<details open id="toc"><summary>In this chapter</summary><ol>'''
for k,label in items+[('Code','Reproduce the checks')]:
    doc+=f'<li><a href="#{k}">{label}</a></li>\n'
doc+=f'''</ol></details><a class="index" href="{site}weight-two-checks.zip">Download the checks ↓</a></nav></aside><main>'''
for k,label in items:
    if k=='Start': label='Classical research for review · 13 December 2026'
    doc+=f'<article id="{k}"><div class="kicker">{label}</div>'+render(k)
    if k!='Start':doc+='<a href="#Start" class="top">Back to summary ↑</a>'
    doc+='</article>\n'
doc+=f'''<article id="Code"><div class="kicker">Reproducibility</div><h2>Checking the results</h2>
<p><a href="{site}weight-two-checks.zip">Download the calculations and data</a> or <a href="{web}tree/main/Classical/WeightTwo">browse the complete sources</a>. Run the following command from the extracted folder or the repository root with Python 3.9 or newer.</p>
<pre><code>python3 -B Classical/WeightTwo/double-top/replay.py</code></pre>
<p>The script uses a temporary copy and only the standard library. It compares the regenerated matrix with the supplied file byte for byte. The computations test arithmetic. The identification of the measured functions, the VOA arguments and the proposed reduction require mathematical review.</p>'''
files=['Verification.txt','replay.py','check_anchor.py','check_word.py','anchor_adams.py','genus_weyl.py','check_local.py','check_global.py','check_rank25.py','check_open.py','word14.csv','../free-points/rank.py','../free-points/verify.py','../free-points/shell.py','../free-points/currents.txt']
for file in files:
    txt='<pre>'+html.escape(read(file))+'</pre>'
    if file!='Verification.txt':doc+='<details><summary>'+file+'</summary>'+txt+'</details>'
    else:doc+=txt
doc+=f'''<a href="#Start" class="top">Back to summary ↑</a></article></main></div>
<footer><a href="{site}research.html">Research guide</a><a href="{base}LICENSING.md">Text CC BY 4.0 · Code Apache 2.0</a></footer>
<script>{read("pair.js")}</script></body></html>'''
ids=re.findall(' id="([^"]+)"',doc)
links=re.findall('href="#([^"]+)"',doc)
assert len(set(ids))==len(ids) and not set(links)-set(ids),set(links)-set(ids)
assert all(item not in doc for item in ['/Users/','PAIRFIGURE','$$','unconverted','<merror'])
assert 'id="arrow"' in doc
(pages/'weight-two.html').write_text(doc)
print('HTML',len(doc),'characters',doc.count('<math '),'formulas',len(links),'internal links')
# Only include the input data and code needed for the arithmetic.
with zipfile.ZipFile(pages/'weight-two-checks.zip','w') as z:
    for rel in ['LICENSE','LICENSE-CONTENT.txt','LICENSING.md','Classical/WeightTwo/REPLAY.txt']:
        z.writestr(zipfile.ZipInfo(rel),(repo/rel).read_bytes(),zipfile.ZIP_DEFLATED)
    for path in sorted(root.parent.glob('*/*')):
        if path.suffix not in ('.py','.csv','.txt') or path.name=='render.py':continue
        z.writestr(zipfile.ZipInfo(path.relative_to(repo).as_posix()),path.read_bytes(),zipfile.ZIP_DEFLATED)
