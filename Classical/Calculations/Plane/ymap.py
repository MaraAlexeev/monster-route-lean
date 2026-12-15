# SPDX-License-Identifier: Apache-2.0
"""From the 16 tree nodes to the full projective plane."""
from itertools import combinations
from certificate import N, A, free, all_cycles
arms=((13,1,25,4,18),(14,12,17,5,24),(16,6,20,7,19))
def name(i):
    return ('P' if i<13 else 'L')+str(i%13)
def cycle(vertices):
    a=min(vertices)
    out=[a,min(A[a]&vertices)]
    while len(out)<12:
        u,=(A[out[-1]]&vertices)-set(out)
        out.append(u)
    assert free(out)
    return out
def layers():
    nodes={0}|{i for arm in arms for i in arm}
    assert len(nodes)==16
    edges={tuple(sorted(e)) for arm in arms for e in zip((0,)+arm,arm)}
    assert edges=={(i,j) for i,j in combinations(sorted(nodes),2) if j in A[i]}
    assert len(edges)==15
    yield {k:[] for k in sorted(nodes)}
    while len(nodes)<26:
        layer={}
        for vertices in sorted(all_cycles,key=lambda s:sorted(s)):
            rest=vertices-nodes
            if len(rest)==1:
                a,=rest
                c=cycle(vertices)
                i=c.index(a)
                layer.setdefault(a,c[i+1:]+c[:i])
        if not layer:break
        yield layer
        nodes.update(layer)
if __name__=='__main__':
    for r,layer in enumerate(layers()):
        print('Round',r,','.join(map(name,sorted(layer))))
        if r>0:
            for i,c in layer.items(): print(name(i),' '.join(map(name,c)))

def render():
    # This static SVG remains readable on its own. The article offers
    # buttons to reveal the two additional layers in turn.
    from pathlib import Path
    from math import hypot
    steps=list(layers())
    assert [len(s) for s in steps]==[16,3,7]
    stage={i:k for k,s in enumerate(steps) for i in s}
    assert set(stage)==set(N)
    xy={0:(315,216),11:(315,35),8:(107,330),3:(523,330),
        2:(58,425),9:(570,425),10:(75,198),15:(505,485),
        21:(175,485),22:(563,198),23:(206,46)}
    for (dx,dy),arm in zip(((-51,-27),(51,-27),(0,57)),arms):
        for r,i in enumerate(arm,1):
            xy[i]=(315+dx*r,216+dy*r)
    assert len(xy)==26
    svg=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 630 535" role="img" aria-labelledby="yt yd">',
         '<title id="yt">Conway’s Y in the plane of order three</title>',
         '<desc id="yd">The central point is P0. The highlighted path starts at P0, then L0, P1 and L12. Three arms each have five steps. Extra nodes complete the 26-node incidence diagram.</desc>',
         '<rect width="630" height="535" rx="12" fill="#f2f3eb"/>']
    edges=[(i,j) for i in range(13) for j in sorted(A[i])]
    assert len(edges)==52
    path={0,13,1,25}
    for k in (2,1,0):
        extra=' style="display:none"' if k else ''
        svg.append(f'<g data-round="{k}"{extra}>')
        for i,j in edges:
            if max(stage[i],stage[j])!=k:continue
            x,y=xy[i]
            a,b=xy[j]
            highlight=i in path and j in path
            ink=('#b74516' if highlight else '#0b5553') if k==0 else ('#a36a11' if k==1 else '#799597')
            stroke=6 if highlight else (4 if k==0 else 2.6)
            # Place the bend to avoid running through labels where possible.
            candidates=[]
            for w in ([0] if k==0 else [0,42,-42,85,-85,138,-138,182,-182,225,-225]):
                h=hypot(a-x,b-y)
                cx=(x+a)/2+w*(b-y)/h
                cy=(y+b)/2-w*(a-x)/h
                score=abs(w)*0.003
                for t in range(2,50):
                    r=t/52
                    xx=(1-r)**2*x+2*r*(1-r)*cx+r*r*a
                    yy=(1-r)**2*y+2*r*(1-r)*cy+r*r*b
                    if not(6<xx<624 and 6<yy<529):score+=50
                    for n,(nx,ny) in xy.items():
                        if n!=i and n!=j and stage[n]<=k:
                            score+=max(0,28-hypot(nx-xx,ny-yy))
                candidates.append((score,cx,cy))
            _,cx,cy=min(candidates)
            svg.append(f'<path d="M{x} {y} Q{cx:.1f} {cy:.1f} {a} {b}" fill="none" stroke="{ink}" stroke-width="{stroke}"/>')
        svg.append('</g>')
    for k in range(3):
        extra=' style="display:none"' if k else ''
        svg.append(f'<g data-round="{k}"{extra} font-family="system-ui,sans-serif" font-size="19" font-weight="610" text-anchor="middle">')
        for i,(x,y) in xy.items():
            if stage[i]!=k:continue
            c=('#a53b12' if i in path else '#065e5b') if not k else ('#925e0c' if k==1 else '#476974')
            fg='white' if i<13 else c
            if i<13:svg.append(f'<circle cx="{x}" cy="{y}" r="23" fill="{c}"/>')
            else:svg.append(f'<rect x="{x-22}" y="{y-20}" width="44" height="40" rx="6" fill="#fffefa" stroke="{c}" stroke-width="2.6"/>')
            svg.append(f'<text x="{x}" y="{y+6}" fill="{fg}">{name(i)}</text>')
        svg.append('</g>')
    svg.append('</svg>')
    output=Path(__file__).resolve().parents[2]/'Papers'/'figures'/'plane-y.svg'
    output.write_text('\n'.join(svg)+'\n')

if __name__=='__main__':
    import sys
    assert [len(s) for s in layers()]==[16,3,7]
    if '--draw' in sys.argv:
        render()
    if '--model' in sys.argv:
        # Optional external comparison. S itself has odd word length.
        from mmgroup.bimm import P3_BiMM
        from importlib.metadata import version
        assert version('mmgroup')=='1.0.8'
        S=P3_BiMM([i for arm in arms for i in (0,*arm[:2])])
        assert S.order()==10
        print('The nine-letter spider word has order ten in the Bimonster implementation.')
