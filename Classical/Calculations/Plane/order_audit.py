# SPDX-License-Identifier: Apache-2.0
"""Two simultaneous fields, one axis set and a pair stabilizer. See OrderAudit.md.

Run python3 -B order_audit.py --all with mmgroup 1.0.8 and NumPy.
--all additionally checks the local axis constructors at all signed labels.
The quotient and orbit argument, including external inputs, is in the note.
"""
import argparse
from collections import defaultdict, deque
from dataclasses import dataclass
from importlib.metadata import version
import json
from pathlib import Path
import sys

import numpy as np
from mmgroup import MM0, MMV, XLeech2
from mmgroup.mm_op import mm_aux_index_extern_to_sparse as sparse
from mmgroup.mm_op import mm_aux_index_sparse_to_leech as leech
from mmgroup.mm_op import mm_aux_index_sparse_to_leech2 as label

directory = Path(__file__).resolve().parent.parent / 'Finite'
sys.path.insert(0, str(directory))
from first import first_sizes

if not __debug__:
    raise RuntimeError('Run with Python assertions enabled')
assert version('mmgroup') == '1.0.8'
fields = (3, 127)
beta = XLeech2('short', 5)
assert beta.value == 0x200
data = json.loads((directory / 'transports.json').read_text())


def word(w, local=False):
    assert w.startswith('M<') and w.endswith('>')
    if w != 'M<1>':
        for atom in w[2:-1].split('*'):
            assert atom[0] in ('dxypl' if local else 'dxyplt') and atom[1] == '_'
    return MM0(w)


@dataclass(frozen=True)
class Paired:
    small: object
    large: object

    def __mul__(self, g):
        return Paired(self.small * g, self.large * g)


def axis(u):
    return Paired(*(MMV(p)('Axis', u) for p in fields))


def first_orbit(P):
    reps = {k: P * word(w) for k, w in data['reps'].items()}
    assert len(reps) == 12
    small = {}
    large = {}
    fixed = set()
    for k, r in reps.items():
        a = r.small.as_bytes()
        small[k] = int(np.count_nonzero(a[300:98580]))
        if not a[98580:].any():
            fixed.add(k)
        A = r.large['A'].astype(np.int64)
        large[k] = int(np.trace(A @ A) % 127)
    assert len(set(small.values())) == len(set(large.values())) == 12
    assert fixed == {'2A', '2B'}
    assert (small['2A'], small['2B'], small['4A']) == (1, 120, 506)
    cert = json.loads((directory / 'first.json').read_text())
    assert sum(len(r['paths']) for r in cert.values()) == 251
    # Every vector comparison in first_sizes checks both components at once.
    sizes = first_sizes(P, reps, word)
    assert sizes['2A'] == 196560 and sizes['2B'] == 11935123200
    assert sizes['4A'] == 8292375 * 24 * 4096 * 2
    print('Paired orbit', sum(sizes.values()), 'from 502 simultaneous transitions')
    return reps, sizes


def partial_frames():
    """Audit the binary step independently of the orbit computation."""
    import fromflag as f
    from collections import Counter
    from itertools import combinations
    pairs = {s for s, shape, *_ in f.short if shape == 'pair'}
    assert len(pairs) == 552
    # Restrict every nonzero character of <w> + even cocode.
    counts = Counter()
    for d in f.representatives:
        for eps in (0, 1):
            if d or eps:
                counts[sum((eps * int(bool(s & f.m)) +
                            ((s >> 12) & d).bit_count()) % 2 == 0
                           for s in pairs)] += 1
    assert counts == {296: 759, 264: 1288, 276: 2048}
    elem = {p | (q << 12) for p in (0, f.omega) for q in range(4096)
            if (q & f.omega).bit_count() % 2 == 0}
    assert len(elem) == 4096 and elem.intersection(f.index) == pairs
    assert {t for t in elem if all(s ^ t in pairs for s in pairs)} == {0, f.omega}
    triality = f.act_x()
    supports = []
    for i in range(24):
        expected = {s for s, _, _, a, b in f.short[:552] if i not in (a, b)}
        assert len(expected) == 506
        # Actually apply triality to the singleton-derived representative.
        A, L, first, second = f.startstate()
        u = f.pauli(0, 1 << i)
        v = f.decode(u)
        A[:] = np.outer(v, v) % 3
        L[f.index[u]] = 2
        A, L, first, second = triality((A, L, first, second))
        assert {f.short[j][0] for j in np.flatnonzero(L)} == expected
        assert np.array_equal(A, np.diag([int(t != i) for t in range(24)]))
        assert np.all(L[np.flatnonzero(L)] == 1)
        assert first[0, i] == 2 and np.count_nonzero(first) == 1 and not np.any(second)
        supports.append(expected)
    assert all(len(a & b) == 462 for a, b in combinations(supports, 2))
    assert set.union(*supports) == pairs
    print('24 omissions of size 46. Hyperplane distribution', dict(counts))


def geometry(all_axes):
    # beta acts diagonally. Triality is a signed permutation on the
    # singleton coordinates (49428:98580) and the two tensor families.
    masks = []
    for p in fields:
        V = MMV(p)
        assert V('Axis', beta) * MM0('t', 1) == V('Axis', beta)
        ones = V('V', np.ones(196884, dtype=np.uint8))
        pos = (ones * MM0(beta)).as_bytes()
        neg = (ones * MM0(-beta)).as_bytes()
        assert np.all((pos == 1) | (pos == p-1))
        assert np.all(pos[:852] == 1)
        assert np.array_equal(pos[:98580], neg[:98580])
        assert np.all(pos[98580:] + neg[98580:] == p)
        fixed = pos == 1
        assert fixed.sum() == 100628
        masks.append(fixed[300:98580])
        for part in (np.ones_like(fixed), fixed):
            # Independent support check for the full span and the +1 span.
            vec = np.zeros(196884, dtype=np.uint8)
            vec[49428:98580] = part[49428:98580]
            images = [(V('V', vec) * MM0('t', e)).as_bytes() != 0 for e in (1, 2)]
            assert not (images[0] & images[1]).any()
            assert all(im.sum() == vec.sum() for im in images)
            assert np.array_equal(images[0] | images[1],
                                  np.r_[np.zeros(98580, dtype=bool), part[98580:]])
    assert np.array_equal(*masks)
    lines = np.empty((98280, 24), dtype=np.int32)
    indices = {}
    for i, row in enumerate(lines):
        leech(sparse(300+i), row)
        b = XLeech2('short', i)
        assert b.value == label(sparse(300+i)) and 0 <= b.value < 1 << 24
        indices[int(b.value)] = i
        assert (b * beta == beta * b) == bool(masks[0][i])
        if all_axes:
            # Check the labels, orientation and local short-axis formula in
            # both fields. No global rational lifting is used.
            sym = np.outer(row, row)
            head = np.r_[np.diag(sym), sym[np.tril_indices(24, -1)]]
            for p in fields:
                expected = np.zeros(196884, dtype=np.uint8)
                expected[:300] = (head * pow(16, -1, p)) % p
                V = MMV(p)
                for u, coeff in [(b, p-2), (-b, 2)]:
                    expected[300+i] = coeff
                    assert np.array_equal(V('Axis', u).as_bytes(), expected), (i, p, coeff)
    assert len(indices) == len(lines)
    assert np.all(np.sum(lines*lines, axis=1) == 32)
    print('Short lines', len(indices), 'positive middle signs', int(sum(masks[0])),
          'both signed axis constructors checked' if all_axes else '')
    return lines, indices, masks[0]


def partners(P, N, reps, sizes, lines, indices, fixed):
    seeds = defaultdict(set)
    for name, (a, b) in data['routes'].items():
        k = name[:-1]
        a, b = word(a), word(b, local=True)
        u = beta * b
        assert P * a == P and N * a * b == reps[k] and P * b == axis(u)
        assert reps[k] * MM0(u) == reps[k]
        seeds[k].add(int(u.value))

    total = 0
    print('Row  product 0  product 1')
    for k, r in reps.items():
        A = r.large['A'].astype(np.int32)
        x = r.large.as_bytes()[300:98580].astype(np.int32)
        q = np.sum((lines @ A) * lines, axis=1)
        # The positive signed Pauli element has middle coefficient -2.
        products = [(q + s * 32 * x) * pow(16, -1, 127) % 127 for s in (-1, 1)]
        counts = [sum(int((v == n).sum()) for v in products) for n in (0, 1)]
        print(k, *counts)
        if k == '4B':
            a = r.small['A'].astype(np.int32)
            y = r.small.as_bytes()[300:98580].astype(np.int32)
            z = np.sum((lines @ a) * lines, axis=1)
            reduced = [(z + s * 32 * y) % 3 for s in (-1, 1)]  # 16 == 1 mod 3
            assert sum(int((v == 0).sum()) for v in reduced) == 57407
            assert counts[0] == 63
            j = 14312
            u = XLeech2('short', j)
            assert u.value == 0x200401 and products[0][j] == 24
            assert reduced[0][j] == 0 and r.small * MM0(u) != r.small
            print('4B negative control: 57407 ternary zeros vs 63 over F127')
        if k == '2A':
            selected = [(v == 0) | (v == 1) | (v == 8) for v in products]
            assert all(np.array_equal(m, fixed) for m in selected)
            assert sum(int((v == 8).sum()) for v in products) == 1
            assert products[0][5] == 8 and products[1][5] == 0
            # A short label with product 1/4 becomes a false positive mod 3.
            assert all(np.all(v[~fixed] == 32) for v in products)
        else:
            for sign, values in enumerate(products):
                for i in np.flatnonzero((values == 0) | (values == 1)):
                    u = XLeech2('short', int(i))
                    if sign:
                        u = -u
                    assert r * MM0(u) == r, (k, i, sign)
        # Prove every orthogonal short partner is reached by pair words.
        gens = [word(s, local=True) for s in data['stabs'][k]]
        assert all(r * g == r for g in gens)
        seen = set(seeds[k])
        todo = deque(seen)
        while todo:
            u = XLeech2(todo.popleft())
            assert products[u.value >> 24][indices[u.value & 0xffffff]] == 0
            for g in gens:
                v = int((u * g).value)
                if v not in seen:
                    todo.append(v)
                    seen.add(v)
        assert len(seen) == counts[0]
        total += counts[0] * sizes[k]
    partners, rem = divmod(total, 196560)
    assert rem == 0 and partners == 11707448673375
    pair_fixer, rem = divmod(8292375 * 2**36 * 244823040, 196560)
    assert rem == 0
    order = sum(sizes.values()) * partners * pair_fixer
    assert order == 808017424794512875886459904961710757005754368000000000
    print('Partners', partners, 'pair fixer', pair_fixer, 'conditional order', order)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    partial_frames()
    P, N = axis(beta), axis(-beta)
    reps, sizes = first_orbit(P)
    partners(P, N, reps, sizes, *geometry(args.all))
