# SPDX-License-Identifier: Apache-2.0
"""Two critical Ising rings with separate flip and swap seams.

Python 3.8+ standard library. Run python3 -B Classical/Notes/twisted_ring.py
from the repo root. No inferred experimental data or Monster Hamiltonian.
"""
from math import cos, pi, sin, sqrt, tan


def bonds(n, seam):
    edges = [(i, i+1, 1) for start in (0, n)
             for i in range(start, start+n-1)]
    if seam == 'B':
        return edges + [(n-1, n, 1), (2*n-1, 0, 1)]
    assert seam in ('P', 'A', 'Z')
    return edges + [(n-1, 0, -1 if seam in ('A', 'Z') else 1),
                    (2*n-1, n, -1 if seam == 'Z' else 1)]


def ground(n, seam, field=1.0):
    """Positive power iteration on shift*I-H in the full 2^(2n) basis.

    H/J = -sum sign_ij Z_i Z_j - field sum X_i.
    A strictly positive diagonal and the bit flips give a primitive matrix.
    The min/max componentwise ratios bound its Perron root in exact arithmetic.
    The reported bracket is a floating-point convergence diagnostic.
    """
    sites = 2*n
    dim = 1 << sites
    shift = sites+1
    edges = bonds(n, seam)
    diag = [shift + sum(sign*(1-2*(((i >> j) ^ (i >> k)) & 1))
                        for j, k, sign in edges) for i in range(dim)]
    masks = [1 << j for j in range(sites)]
    v = [1.0]*dim
    for _ in range(10000):
        w = [d*a for d, a in zip(diag, v)]
        for mask in masks:
            for i in range(dim):
                w[i] += field*v[i ^ mask]
        ratio = [a/b for a, b in zip(w, v)]
        lo, hi = min(ratio), max(ratio)
        if hi-lo < 2e-10:
            norm = sqrt(sum(a*a for a in v))
            return shift-(hi+lo)/2, [a/norm for a in v]
        scale = max(w)
        v = [a/scale for a in w]
    raise ArithmeticError('ground state iteration did not converge')


def exact(n):
    angle = pi/(2*n)
    periodic = -2/sin(angle)
    anti = -2/tan(angle)
    return dict(P=2*periodic, A=periodic+anti, B=-2/sin(angle/2), Z=2*anti)


def verify_order(n, ref):
    """On the untwisted rings, compare AB with BA on two input states."""
    mask = (1 << n)-1

    def flip(i):
        return i ^ mask

    def swap(i):
        return ((i & mask) << n) | (i >> n)

    dim = len(ref)
    for i in range(dim):
        assert flip(swap(flip(swap(i)))) == dim-1-i
    # Apply Z on the first site to change the global flip parity.
    odd = [a*(-1 if i & 1 else 1) for i, a in enumerate(ref)]
    for v, expected in ((ref, 1), (odd, -1)):
        x = sum(v[swap(flip(i))]*v[flip(swap(i))] for i in range(dim))
        assert abs(x-expected) < 1e-9


def run(n, field=1.0):
    results = {s: ground(n, s, field) for s in 'PABZ'}
    ref_energy, ref = results['P']
    energies = {s: pair[0] for s, pair in results.items()}
    verify_order(n, ref)
    if field == 1.0:
        for s, value in exact(n).items():
            assert abs(energies[s]-value) < 2e-9
    a, b, z = (energies[s]-ref_energy for s in 'ABZ')
    assert abs(z-2*a) < 2e-9
    if field == 1.0:
        assert abs(a/b-1-cos(pi/(4*n))) < 1e-8
    # Squared ground overlap is the lowest spectral weight of the seam quench.
    def overlap(s):
        return sum(x*y for x, y in zip(ref, results[s][1]))**2
    print(f'{n:2d}  {field:.1f}    {a:.7f}    {b:.7f}    {z:.7f}   '
          f'{a/b:.6f}     {overlap("A"):.6f}   {overlap("B"):.6f}')


if __name__ == '__main__':
    print(' N   h/J    shift A      shift B      shift Z       A/B       prob A     prob B')
    for size in (4, 5, 6):
        run(size)
    run(6, 1.5)
    print("ABAB = global flip. Coherent AB versus BA gives +1 and -1 on the two test states.")
