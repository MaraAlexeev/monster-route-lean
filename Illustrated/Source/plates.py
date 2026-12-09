"""Generate accessible plates. Each figure also has a complete static reading."""
from geometry import MARKS

def plate(key,title,inside,caption):
    return f'''<figure class="plate" id="fig-{key}"><div class="platehead"><span>Figure <b class="number"></b></span><strong>{title}</strong></div>{inside}<figcaption>{caption}</figcaption></figure>'''

def route():
    blocks=[('Three copies of E<sub>8</sub>','744','720 root vectors and 24 Cartan directions'),('Leech','24','24 Cartan directions and no roots'),('Moonshine','0','No weight-one states')]
    out='<div class="route">'
    for i,(name,num,desc) in enumerate(blocks):
        if i: out+='<div class="arrow"><span>order '+['','30','2'][i]+'</span><i aria-hidden="true">⟶</i></div>'
        out+=f'<div class="node"><strong>{name}</strong><div class="count">{num}</div><small>currents</small><p>{desc}</p></div>'
    out+='</div><div class="equal">All three have dimension <b>196,884</b> at weight two.</div>'
    return plate('route','Weight-one dimensions in the two-step construction',out,'The large numbers give the dimensions of the weight-one spaces. The first operation uses a principal shift of order 30. The second uses a lift of lattice inversion. The common dimension at weight two does not determine the multiplication.')

def alcove():
    pts=[(44+91*i,82) for i in range(8)]+[(499,202)]
    art='<svg viewBox="0 0 730 265" role="img" aria-label="Affine E eight diagram. The chain has marks one, two, three, four, five, six, four, two. A branch of mark three joins the six.">'
    art+='<path d="M44 82H681 M499 82V202" stroke="#536878" stroke-width="3"/>'
    for i,((x,y),m) in enumerate(zip(pts,MARKS)):
        art+=f'<g data-wall="{i}"><circle cx="{x}" cy="{y}" r="26" fill="white" stroke="#135d64" stroke-width="2.5"/>'
        if i==0:art+=f'<circle cx="{x}" cy="{y}" r="21" fill="none" stroke="#135d64"/>'
        art+=f'<text x="{x}" y="{y+9}" font-size="29">{m}</text><text class="label" x="{x}" y="{y-43}" font-size="19">× 1</text></g>'
    art+='</svg>'
    ui='<div class="controls js"><label>Wall <select id="wall">'+''.join(f'<option value="{i}">{("Affine" if i==0 else "Branch" if i==8 else "Chain "+str(i+1))} · mark {m}</option>' for i,m in enumerate(MARKS))+'</select></label><button id="minus" aria-label="Decrease this wall label">−</button><button id="plus" aria-label="Increase this wall label">+</button><button id="reset">Reset</button></div>'
    return plate('alcove','The order bound from the affine E₈ diagram',art+ui+'<output class="eq" id="sum" aria-live="polite">1 + 2 + 3 + 4 + 5 + 6 + 4 + 2 + 3 = 30</output>','Each circle gives an affine mark. The double circle denotes the affine node. The order bound comes from the sum of the marks multiplied by positive integer labels. Setting every label to one gives the minimum, 30. Increasing a label by one adds the corresponding mark to the sum. This necessary condition alone does not establish existence for larger sums.')
