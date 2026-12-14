"""Three exact plane sections for the commuting hyperplane argument."""
def chord_figure():
    result = ['''<figure class="chords"><svg xmlns="http://www.w3.org/2000/svg" role="img" viewBox="0 0 720 280" aria-labelledby="geom-title geom-caption">
<title id="geom-title">The last coordinate and the sphere</title>
<desc>In each panel a vertical line fixes all coordinates except the last one. A distance from the center smaller than the radius gives two possible values. Equality gives one. A larger distance gives none.</desc>
<g font-family="Georgia, serif" font-size="18" fill="#192d38" text-anchor="middle">''']
    for index,(distance,intersections,label,condition) in enumerate([(48,[-64,64],"Two points","‖ℓ‖ &lt; √564"),(80,[0],"One point","‖ℓ‖ = √564"),(100,[],"No real point","‖ℓ‖ &gt; √564")]):
        offset=107+index*240
        result.append(f'''<g transform="translate({offset},110)">
<circle r="80" stroke="#366a65" fill="#eff5ef" stroke-width="1.8"/>
<path d="M-94 0 H111" stroke="#97aaa5" stroke-width="1.2" stroke-dasharray="4 4"/>
<path d="M0 0 H{distance}" stroke="#386384" stroke-width="3"/>
<path d="M{distance} -96 V96" stroke="#ae512f" stroke-width="2"/>
<circle r="3.5" fill="#192d38"/><text y="19" x="-5">0</text>
<text y="-7" x="{distance/2}" fill="#234e70" font-style="italic">ℓ</text>
<text y="121" x="13" font-size="19" font-weight="bold">{label}</text>
<text y="148" x="13">{condition}</text>''')
        for y in intersections:
            result.append(f'<circle cx="{distance}" cy="{y}" r="5.5" fill="#a84425" stroke="#ffffff" stroke-width="1.5"/>')
            if index==0:
                result.append(f'<text x="{distance+20}" y="{y+5}" fill="#863315" font-style="italic">x{"₊" if y<0 else "₋"}</text>')
        result.append('</g>')
    result.append('''</g></svg><figcaption id="geom-caption">Each vertical line varies just the last coordinate. The blue segment measures the distance of the line from the center. The weighted average of the squared distances is at most 564, so at least one line meets the sphere.</figcaption></figure>''')
    return ''.join(result)


def trace_figure():
    """A local arithmetic illustration of 92 minus 48 per extra direction."""
    return '''<figure class="trace" aria-label="Upper bound for the trace on a subspace">
<div class="tracelabel"><label for="dimension">Subspace dimension</label><output id="tracedim" for="dimension">3</output></div>
<input id="dimension" type="range" min="1" max="7" step="1" value="3" aria-describedby="tracenote"/>
<div class="marks" aria-hidden="true"><span>1</span><span>2</span><span>3</span><span>4</span><span>5</span><span>6</span><span>7</span></div>
<svg xmlns="http://www.w3.org/2000/svg" role="img" aria-label="The one positive contribution is 92. Each further direction subtracts at least 48." viewBox="0 0 660 152">
<g font-size="18" text-anchor="middle" font-family="Georgia, serif">
<rect x="482" y="12" width="138" height="40" rx="4" fill="#12655b"/>
<text x="551" y="38" fill="#fff">+92</text>
<g id="losses"><rect x="410" y="12" width="70" height="40" rx="4" fill="#8c432d"/><text x="445" y="38" fill="#fff">−48</text><rect x="338" y="12" width="70" height="40" rx="4" fill="#8c432d"/><text x="373" y="38" fill="#fff">−48</text></g>
<path d="M32 80H637" stroke="#9daea9"/><path d="M481 4V104" stroke="#536561" stroke-width="1.5"/>
<text x="481" y="124" font-size="16" fill="#536561">0</text>
<path id="boundline" d="M481 80H475" stroke="#1e435f" stroke-width="6"/>
<circle id="bounddot" cx="475" cy="80" r="7" fill="#1e435f"/>
<text x="34" y="112" font-size="17" text-anchor="start" fill="#1e435f">Trace upper bound</text>
<text id="boundtext" x="34" y="139" font-size="23" text-anchor="start" fill="#1e435f">92 − 2 × 48 = −4</text>
</g></svg>
<figcaption id="tracenote">This is the largest trace the spectral estimate permits, after dividing by the total weight. From dimension three on, zero is impossible.</figcaption>
<script>
(function(){
  const byId=(id)=>document.getElementById(id), slider=byId('dimension');
  function refreshTraceBound(){
    const e=Number(slider.value), k=e-1, value=92-48*k, pos=481+value*1.5;
    byId('tracedim').textContent=e;
    let blocks='';
    for(let i=1;i<=k;i++){
      const x=482-72*i;
      blocks+='<rect x="'+x+'" y="12" width="70" height="40" rx="4" fill="#8c432d"/><text x="'+(x+35)+'" y="38" fill="#fff">−48</text>';
    }
    byId('losses').innerHTML=blocks;
    byId('boundtext').textContent='92 − '+k+' × 48 = '+String(value).replace('-','−');
    byId('bounddot').setAttribute('cx',pos);
    byId('boundline').setAttribute('d','M481 80H'+pos);
    slider.setAttribute('aria-valuetext',e+' dimensions, upper bound '+value);
  }
  slider.addEventListener('input',refreshTraceBound);
  refreshTraceBound();
})();
</script></figure>'''
