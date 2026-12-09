"""Exact diagrams for the prime proof. Each default state works offline without scripts."""
from html import escape
from plates import plate

ink='#162f40'
sea='#086066'
rust='#9b4222'
muted='#526776'
gold='#ffe5aa'
def t(x,y,value,size=15,col=ink,weight=400):
    return f'<text x="{x}" y="{y}" text-anchor="middle" font-size="{size}" fill="{col}" font-weight="{weight}">{escape(str(value))}</text>'
def svg(w,h,title,body,attrs=''):
    return f'<svg {attrs} viewBox="0 0 {w} {h}" role="img" aria-label="{escape(title)}"><title>{escape(title)}</title>{body}</svg>'
def sel(key,label,opts):
    items=''.join(f'<option value="{v}">{escape(str(s))}</option>' for v,s in opts)
    return f'<label>{label} <select id="pp-{key}">{items}</select></label>'
def states(key,title,controls,views,caption):
    main=next(iter(views))
    def read(k):
        art,note=views[k]
        return f'<div class="pp-art">{art}</div><p class="pp-note">{note}</p>'
    body=f'<div class="controls js">{controls}</div><div id="pp-{key}-view" aria-live="polite" aria-atomic="true">{read(main)}</div>'
    # Templates are inert and have no duplicated IDs. Screen readers see just the selected illustration.
    body+=''.join(f'<template data-plate="{key}" data-view="{k}">{read(k)}</template>' for k in views)
    return plate(key,title,body,caption)

def subgroup(n,d):
    return {(i,j) for i in range(0,n,d) for j in range(0,n,n//d)}
def board(n,d,H,K,color,shape):
    step=206/n
    def pos(i,j):return 40+(i+.5)*step,253-(j+.5)*step
    s=t(143,22,f'H{str(d).translate(str.maketrans("0123456789","₀₁₂₃₄₅₆₇₈₉"))}',23,color,650)
    s+=f'<rect x="40" y="47" width="206" height="206" fill="#f6f7f3" stroke="#bdcbc9"/>'
    for i in range(n):
        x,y=pos(i,i)
        s+=t(x,272,i,13)+t(26,y+4,i,13)
        for j in range(n):
            a,b=pos(i,j)
            rad=min(step*.32,9)
            if (i,j) in K:
                s+=f'<path data-shared="{i},{j}" transform="translate({a} {b})" d="M0 -{rad} L{rad} 0 0 {rad} -{rad} 0Z" fill="{gold}" stroke="{ink}" stroke-width="1.7"/>'
            elif (i,j) in H:
                if shape=='dot':s+=f'<circle data-own="{i},{j}" cx="{a}" cy="{b}" r="{rad*.83}" fill="{color}"/>'
                else:s+=f'<rect data-own="{i},{j}" x="{a-rad*.78}" y="{b-rad*.78}" width="{rad*1.56}" height="{rad*1.56}" fill="{color}"/>'
            else:s+=f'<circle cx="{a}" cy="{b}" r="1.65" fill="#b2c1c2"/>'
    s+=t(29,39,'j',16)+t(259,271,'i',16)
    return svg(280,285,f'H sub {d}, labels (i,j) with i a multiple of {d} and j a multiple of {n//d}. Gold diamonds are shared.',s)
def boxes():
    cases=[(6,6,2),(6,2,1),(6,6,3),(6,3,1),(12,12,6),(12,6,3),(12,3,1)]
    opt=[];views={}
    for n,d,e in cases:
        H,G=subgroup(n,d),subgroup(n,e)
        K=H&G;p=d//e
        assert len(H)==len(G)==n and len(K)*p==n
        k=f'{n}-{d}-{e}'
        opt.append((k,f'n = {n}  ·  {d} → {e}'))
        art=board(n,d,H,K,sea,'dot')+board(n,e,G,K,rust,'square')
        pairs=', '.join(f'({i}, {j})' for i,j in sorted(K))
        note=f'<strong>Order {p}.</strong> Each side has {n} labels. The {len(K)} gold diamond'+('s mark' if len(K)!=1 else ' marks')+' their intersection, '+pairs+'.'
        views[k]=(art,note)
    return states('boxes','Two extensions of a common fixed algebra',sel('step','Divisors',opt),views,
        'The horizontal coordinate is the twist index <i>i</i> and the vertical coordinate is the character index <i>j</i>. Diamonds mark common summands. Circles belong only to the first extension and squares only to the second. At order six the two divisor chains are 6 → 2 → 1 and 6 → 3 → 1. Transposing the grid interchanges the two intermediate subgroups. At order twelve the factor two occurs twice.')
def mirror():
    views={}
    for n in [6,2,3,5]:
        s=t(230,20,'Extension   ·   even charges',17,muted,550)
        def tile(x,y,charge,lab,active):
            fill=('#dcefed' if charge>0 else '#fae6dc' if charge<0 else gold) if active else '#f0f1ef'
            col=(sea if charge>0 else rust if charge<0 else ink) if active else muted
            return (f'<g data-q="{charge}" data-label="{lab}"><rect x="{x-37}" y="{y}" width="74" height="57" rx="5" fill="{fill}" stroke="{col}" stroke-width="{1.6 if active else .6}"/>'
                +t(x,y+21,('+' if charge>0 else '')+str(charge).replace('-','−'),19,col,650)+t(x,y+44,lab,16,col)+'</g>')
        for q in [-4,-2,0,2,4]:
            j=q//2
            s+=tile(230+q*44,39,q,f'({j%n}, {-j%n})',abs(q)<=2)
        s+=t(142,116,'f',18,rust)+t(230,116,'U',18)+t(318,116,'e',18,sea)
        s+=f'<path d="M142 124 Q230 163 318 124 M142 124 l6 10 M142 124 l12 -1 M318 124 l-6 10 M318 124 l-12 -1" fill="none" stroke="{ink}" stroke-width="1.8"/>'
        s+=t(230,170,'The same reflection on both spaces',16,ink)
        s+=f'<path d="M186 209 Q230 164 274 209 M186 209 l4 -11 M186 209 l12 -2 M274 209 l-4 -11 M274 209 l-12 -2" fill="none" stroke="{ink}" stroke-width="1.8"/>'
        for q in [-3,-1,1,3]:
            j=(q-1)//2
            s+=tile(230+q*44,218,q,f'({(1+j)%n}, {-j%n})',abs(q)==1)
        s+=t(230,309,'One ordinary module   ·   odd charges',17,muted,550)
        note=f'At order {n}, charges two and minus two carry labels (1, {n-1}) and ({n-1}, 1). On the lower line the same operator exchanges (1, 0) and (0, 1).'
        if n==2:note+=' The upper labels coincide at this order. The charges are still different.'
        views[n]=(svg(460,324,'The Weyl reflection negates charge. Above, it interchanges the roots of charges two and minus two. Below, it exchanges the highest spaces of charges one and minus one.',s),note)
    return states('mirror','The Weyl reflection exchanges the two generators',sel('n','Order',[(n,n) for n in views]),views,
        'Each box gives the integer charge and the label of its Heisenberg highest space. Both rows extend in both directions. At charge zero this space is the fixed algebra. The current <i>H</i> is obtained by applying the lattice oscillator to the vacuum. The reflection acts nontrivially on the fixed algebra since it exchanges two inequivalent modules.')
def heat(p,r,stage):
    a0=pow(r,-1,p)
    step=min(51,306/(p-1));x0=100;y0=73
    w=x0+step*(p-1)+14;h=y0+step*(p-1)+12
    if p==2:step=70;w=202;h=158
    s=t(x0+step*(p-1)/2,17,'Pole index k',15)+t(19,46,'a',16)+t(52,46,'uₐ',15)
    for k in range(1,p):s+=t(x0+(k-.5)*step,47,k,15)
    for a in range(1,p):
        u=r*a%p;y=y0+(a-1)*step
        if a==a0:s+=f'<rect x="3" y="{y-1}" width="{w-9}" height="{step+2}" rx="4" fill="{gold}" stroke="{rust}"/>'
        s+=t(19,y+step/2+5,a,16,ink,650)+t(52,y+step/2+5,u,16)
        for k in range(1,p):
            x=x0+(k-1)*step;d=k//u if k%u==0 else 0
            if stage=='result':
                value='1' if k==1 else '0';bg=sea if k==1 else '#f0f1ef';fg='white' if k==1 else muted
            elif stage=='bound' and a==a0:
                value='≤1' if k==1 else '0';bg=gold if k==1 else '#fae6dc';fg=rust
            else:
                value=str(d) if d else '·';bg=sea if d else '#edf1ef';fg='white' if d else muted
            s+=f'<g data-ak="{a},{k}" data-val="{value}"><rect x="{x+2}" y="{y+2}" width="{step-4}" height="{step-4}" rx="2" fill="{bg}"/>'+t(x+step/2,y+step/2+6,value,17,fg,650)+'</g>'
    note={'sum':f'For r = {r}, the entries are coefficients of the unknown multiplicities. A dot means coefficient zero. Row {a0} has u = 1, so it displays every coefficient from 1 to {p-1}.',
          'bound':f'Row {a0} shows bounds on multiplicities. A coefficient greater than one forces multiplicity zero. Other rows show coefficients. Changing r selects a different row when p exceeds two.',
          'result':f'The entries are the multiplicities after imposing all equations. Only k = 1 can contribute. For r = {r} the only contributing row is {a0}, so its multiplicity at k = 1 is one.'}[stage]
    if p==2:note+=' For p = 2 both series contribute equally before division by 2p.'
    return svg(w,h,f'Prime {p}, unit {r}. Row {a0} is outlined. '+note,s),note
def torsion():
    views={f'{p}-{r}-{st}':heat(p,r,st) for p in [5,2,3,7] for r in range(1,p) for st in ['sum','bound','result']}
    controls=sel('prime','Prime',[(p,p) for p in [5,2,3,7]])+sel('unit','Unit',[(i,i) for i in range(1,5)])+sel('stage','Show',[('sum','Coefficients'),('bound','Bounds in the selected row'),('result','Multiplicities')])
    return states('torsion','Multiplicity constraints for each unit modulo p',controls,views,
        'Column <i>k</i> corresponds to weight 1 − <i>k</i>/<i>p</i>. The sum of the coefficients times their respective multiplicities is one. For <i>p</i> = 5 and <i>r</i> = 2, row three is selected because 2 × 3 ≡ 1 modulo 5. Its last coefficient is four, so the corresponding multiplicity must be zero.')
