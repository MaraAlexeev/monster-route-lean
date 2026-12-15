# SPDX-License-Identifier: Apache-2.0
"""Render the compact rule sheet alongside the research papers."""
def rule_card(root,out,pandoc):
    from pathlib import Path
    import subprocess
    path=root/'Classical'/'Calculations'/'Plane'
    source=(path/'RuleCard.md').read_text()
    body=subprocess.run([pandoc,'-f','markdown-implicit_figures-raw_tex-smart+tex_math_dollars','-t','html5','--mathml','--wrap=none','--fail-if-warnings'],input=source,text=True,check=True,stdout=subprocess.PIPE).stdout
    doc='''<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Two moves from thirteen points · Rule sheet</title>
<style>
body{color:#162f40;background:#fbfaf5;font:18px/1.47 Georgia,serif;max-width:52rem;margin:2em auto;padding:0 4%}
strong,a{color:#006560}h1{font-size:2em;letter-spacing:-.04em;font-weight:normal;line-height:1.1}
th,td{padding:.35em .6em;text-align:left;border-bottom:1px solid #bccfc8}table{width:100%;border-collapse:collapse}
body>table{display:block;overflow:auto}math{font-family:"STIX Two Math","Cambria Math",math}math[display=block]{display:block;text-align:center;overflow:auto;margin:.5em 0}
header,footer{font:14px system-ui,sans-serif;display:flex;justify-content:space-between;gap:10px;flex-wrap:wrap}
footer{border-top:1px solid #bccfc8;padding-top:.6em}header button{background:none;color:#006560;border:0;text-decoration:underline;cursor:pointer;font:inherit}
@media(max-width:600px){math{display:inline-block;vertical-align:middle;overflow:auto;max-width:100%;padding:3px 0}body{font-size:17px}}
@page{margin:13mm}
@media print{body{font:11pt/1.18 Georgia,serif;padding:0;background:white;margin:0;max-width:none}header{display:none}footer{font-size:8pt}h1{font-size:20pt;margin:.15em 0 .35em}p{margin:.48em 0}td,th{padding:.16em .35em}math[display=block]{margin:.3em 0;overflow:visible}body>table{display:table;overflow:visible}}
</style>
<header><a href="from-the-plane.html">← Proof and calculator</a><button onclick="window.print()">Print this sheet</button></header>'''+body+'''
<footer><span>After Norton, Conway and Seysen · AI-generated proposal · CC BY 4.0</span><a href="from-the-plane.html">Derivation and sources</a></footer></html>'''
    (out/'rule-card.html').write_text(doc)
