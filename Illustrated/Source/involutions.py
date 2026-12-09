"""The current count along the lattice 2-neighbour chain, in blocks of 24."""
from plates import plate


def involutions():
    # The first five entries are lattice theories. Their weight-one space
    # has one vector per root and a Cartan subalgebra of rank 24.
    rows = [('<i>E</i><sub>8</sub><sup>3</sup>', 24 + 3 * 240),
            ('<i>D</i><sub>8</sub><sup>3</sup>', 24 + 3 * (2 * 8 * 7)),
            ('<i>D</i><sub>4</sub><sup>6</sup>', 24 + 6 * (2 * 4 * 3)),
            ('<i>A</i><sub>1</sub><sup>24</sup>', 24 + 24 * 2),
            ('Leech', 24), ('Moonshine', 0)]
    assert [d + 24 for _, d in rows] == [24 * 2**k for k in range(5, -1, -1)]
    lines = []
    for i, (name, d) in enumerate(rows):
        blocks = '<i></i>' * (d // 24) + '<i class="iv-extra"></i>'
        lines.append(f'''<li><span class="iv-step">Step {i}</span>
          <span class="iv-name">{name}</span>
          <span class="iv-bar" aria-hidden="true">{blocks}</span>
          <span class="iv-value"><span class="iv-current">{d}</span>
          <span class="iv-shift">{d + 24}</span></span></li>''')
    inside = '''<fieldset class="iv-choice"><legend>Quantity shown</legend>
       <label><input type="radio" name="iv-quantity" value="plain"> Currents</label>
       <label><input type="radio" name="iv-quantity" value="shifted" checked> Currents + 24</label>
       </fieldset><p class="iv-print">Number of currents plus 24</p>
       <ol class="iv-steps">''' + ''.join(lines) + '''</ol>
       <div class="iv-key"><span><i></i>24 currents</span>
       <span class="iv-shift"><i class="iv-extra"></i>24 added for the bound</span></div>'''
    return plate('involutions', 'Weight-one dimensions for five successive involutions', inside,
        'The first four labels give the root systems of the successive lattices. '
        'The inversion orbifold of the Leech lattice theory has no currents. Adding 24 to each dimension gives '
        'a quantity that halves at each step, attaining equality in the bound. '
        'The five orders have product 2<sup>5</sup> = 32. The '
        '<a href="#fig-route">optimal two-step path</a> has product 30 × 2 = 60.')
