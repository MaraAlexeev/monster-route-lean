# SPDX-License-Identifier: Apache-2.0
"""Signed translations forced by comparing two lines. See Partial.md.

No triality matrix is read. All steps use only signed Pauli labels and the
prescribed singleton cycle. edges() yields (j, source, target, mask, sign).
The sign belongs to the conjugate of the j-th frame, not to a Fourier entry.
"""
from collections import Counter
import fromflag as f

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def rotate(label, j):
    for _ in range(j % 13):
        label = f.singer(label)
    return label


def polar(label, other):
    return (f.mul(label, other) ^ f.mul(other, label)) // f.Z


def predict(label, j):
    """Evaluate (-1)^(1+c) w^y using W x^-1 -> N -> W."""
    v = rotate(label, -j)
    _, shape, d, i = f.short[f.index[v % f.Z]]
    assert shape == 'single'
    q = rotate(f.omega, -j)
    a, l = q & f.m, (q >> 12) & f.m
    assert (l & f.omega).bit_count() % 2 == 0
    c = int(13-j not in f.D)
    exponent = (v // f.Z + 1 + c + q // f.Z
                + (l & (d ^ a)).bit_count() + (f.code[a] >> i))
    # The destination W_(d+a,i) has a unique positive representative.
    word = f.code[d ^ a]
    flip = ((word >> i) + word.bit_count() // 4) & 1
    out = f.pauli(d ^ a ^ (flip * f.omega), 1 << i)
    return rotate(out ^ ((exponent & 1) * f.Z), j)


def edges():
    """Check the signed comparison and return each forced octad edge."""
    w = f.omega
    for j in range(1, 13):
        r = rotate(w, j)
        p = f.point(13-j)
        assert polar(w, r) == 0
        assert polar(w, p) == int(13-j not in f.D)
        assert polar(r, p) == int(j not in f.D)
        h, m = r & f.m, (r >> 12) & f.m
        pair_count = octad_count = 0
        for i, record in enumerate(f.short):
            label, shape, d, E, *_ = record
            if polar(label, w) or not polar(label, r):
                continue
            target = predict(label, j)
            if shape == 'pair':
                assert target == label ^ f.omega
                pair_count += 1
                continue
            assert shape == 'octad'
            A = f.code[d] & f.code[h]
            e = ((f.theta[d] & h).bit_count() + (m & d).bit_count()) & 1
            assert (e + (A & E).bit_count()) % 2 == 1
            F = E ^ A
            shift = f.omega if F.bit_count() & 2 else 0
            expected = f.pauli(d ^ shift, F)
            assert target == expected ^ (e * f.Z)
            octad_count += 1
            yield j, i, f.index[expected], A, 1-2*e
        assert (pair_count, octad_count) == (256, 23296)


def components():
    """Return the least short-label index in each octad vertex's component."""
    roots = list(range(len(f.short)))

    def root(i):
        while roots[i] != i:
            roots[i] = roots[roots[i]]
            i = roots[i]
        return i

    for _, i, k, _, _ in edges():
        a, b = root(i), root(k)
        roots[max(a, b)] = min(a, b)
    return [root(i) for i in range(len(f.short))]


if __name__ == '__main__':
    roots = components()
    counts = Counter(len(set(roots[i:i+64])) for i in range(552, 49128, 64))
    assert counts == {1: 432, 2: 252, 3: 36, 4: 18, 6: 12, 12: 9}
    print('Twelve signed comparisons passed, each on 23,296 octad and 256 pair labels.')
    print('Octads by number of components', sorted(counts.items()))
