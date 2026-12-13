"""Finite-temperature sign comparison. Use Python 3.10+ without -O.

The crossover is for information per preparation. The entropy comparison
is distinct. No third-party packages. The optional --chart writes the SVG.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
from sys import argv

PI = D('3.141592653589793238462643383279502884197169399375105820974944592307816406')


def stats(t, prec=65):
    with localcontext() as ctx:
        ctx.prec = prec
        t = D(str(t))
        assert t > 0
        q = (-2*PI*t).exp()
        a = b = D(1)
        der, qn, n = D(1), q, 1
        while qn > D(10)**(-prec):
            a *= 1 + qn
            b *= 1 - qn
            der += 24*n*qn/(1+qn)
            n += 1
            qn *= q
        f = 1/(q*a**24)
        osc = 1/(q*b**24)
        # J = j-744. Differentiate with respect to t.
        j0 = (f+256)**3 / f**2 - 744
        dj = 2*PI*f*der*(1-196608/f**2-33554432/f**3)
        leech = j0+24
        coupled = j0*leech-184320
        neutral_c = (leech+f)/2
        draw_ratio = neutral_c * leech / coupled
        sl = leech.ln()-t*dj/leech
        sc = coupled.ln()-t*(2*j0+24)*dj/coupled
        assert sl > 0 and sc > 0
        p = osc / leech
        bias = f / osc
        assert 0 < p <= 1 and 0 < p*draw_ratio <= 1 and 0 < bias < 1
        # Sum the even series where direct subtraction loses precision.
        if bias < D('0.01'):
            term, k, kl = bias**2, 1, D(0)
            while True:
                prev = kl
                kl += term / (2*k*(2*k-1))
                if kl == prev:
                    break
                term *= bias**2
                k += 1
        else:
            kl = ((1+bias)*(1+bias).ln()+(1-bias)*(1-bias).ln())/2
        return draw_ratio, draw_ratio*sl/sc, p*kl, p*kl/sl


def crossover(prec):
    with localcontext() as ctx:
        ctx.prec = prec
        lo, hi = D(1), D('1.25')
        assert stats(lo, prec)[0] < 1 < stats(hi, prec)[0]
        for _ in range(85):
            mid = (lo+hi)/2
            if stats(mid, prec)[0] < 1:
                lo = mid
            else:
                hi = mid
        return (lo+hi)/2


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert 196560 - 2*47104 + 2*4096 == 110544
    assert 110544 + 324 + 98580 == 209448 == 2*196884 - 184320
    assert abs(crossover(50)-crossover(65)) < D('1e-23')
    print("Equal per draw at t =", crossover(65))
    print("t         ratio/draw   ratio/entropy   Leech nats/draw   Leech nats/entropy")
    for t in ('0.1','0.2','0.5','0.75','1','1.03','1.05','1.1','1.25','1.5','2'):
        a, b, c, d = stats(t)
        print(f"{t:<8} {a:.8f}   {b:.8f}      {c:.5E}        {d:.5E}")
        assert all(abs(v/u-1) < D("1e-26") for v,u in zip((a,b,c,d),stats(t,55)))
    assert abs(stats('0.1')[0]-D('0.5')) < D('1e-15')
    assert abs(stats('0.1')[1]-D('0.25')) < D('1e-15')


def chart():
    def x(t):
        return 86+804*(t-.2)/1.8

    def y(v):
        return 423-306*(v-.2)/.9

    def label(x0, y0, txt, size=16, anchor='start', color='#183047', weight='normal'):
        return (f'<text x="{x0:.1f}" y="{y0:.1f}" text-anchor="{anchor}" fill="{color}" '
                f'font-size="{size}" font-weight="{weight}">{txt}</text>')

    lines = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 506" width="960" height="506" role="img" aria-labelledby="title desc">',
             '<title id="title">Coupled theory compared with Leech inversion</title>',
             '<desc id="desc">At high temperatures the coupled example carries half the information per sample and one quarter per entropy. Per sample it overtakes Leech near inverse temperature 1.0304. The entropy ratio stays below one on the plotted grid.</desc>',
             '<rect width="960" height="506" rx="12" fill="#fafaf6"/>',
             '<g font-family="Helvetica Neue,Arial,sans-serif">',
             label(42, 40, "Sign information relative to the Leech theory", 26, weight='bold'),
             label(42, 70, "The coupled example wins when a curve is above 1.", 18)]
    for v in (.25, .5, .75, 1):
        color = '#55677a' if v == 1 else '#d4dce2'
        lines.append(f'<path d="M86 {y(v)}H890" stroke="{color}" stroke-width="1.5"/>')
        lines.append(label(72,y(v)+6, str(v),17,'end'))
    for t in (.2,.5,.75,1,1.25,1.5,1.75,2):
        lines.append(label(x(t),449,str(t),16,'middle'))
    data = [(t, stats(t)) for t in (.2+1.8*i/360 for i in range(361))]
    for i, color in enumerate(('#a5481e','#066973')):
        pts = ' '.join(f'{x(t):.2f},{y(float(d[i])):.2f}' for t,d in data)
        lines.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="3.6"/>')
    xc = x(float(crossover(55)))
    lines.extend([f'<circle cx="{xc:.2f}" cy="{y(1)}" r="5.5" fill="#a5481e"/>',
                  label(xc-5,130,'1.0304',16,'middle','#863a1b','bold'),
                  label(188,291,'Per draw',18,'start','#a5481e','bold'),
                  label(216,384,'Per unit of entropy',18,'start','#066973','bold'),
                  label(86,484,'Hotter',16),
                  label(486,484,'Dimensionless inverse temperature t',18,'middle'),
                  label(890,484,'Colder',16,'end'),'</g></svg>'])
    Path(__file__).with_name('thermal_sign.svg').write_text('\n'.join(lines)+'\n')


if __name__ == '__main__':
    check()
    if '--chart' in argv:
        chart()
