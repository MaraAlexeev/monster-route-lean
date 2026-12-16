# SPDX-License-Identifier: Apache-2.0
"""Finite calculations for ThreeTests.md. Requires NumPy and fromflag.py.
No second move, table of cycles or Monster group is used.
"""
from collections import Counter
from itertools import combinations
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")


def representative(d):
    return min(d, d ^ f.omega)


def sources():
    """Regular vertices with a regular vertex of the opposite parity."""
    odd = [h for h in f.span([f.points({i}) for i in f.infty])
           if h.bit_count() % 2]
    regular = {d for d in f.representatives if f.code[d].bit_count() == 12}
    result = {d for d in regular if any(d ^ h in regular for h in odd)}
    assert len(result) == 1242
    return result


def coverage(seed, chosen):
    # The quotient by the chosen bits amounts to zeroing those coefficients.
    # On the remaining affine positions there is still complementation.
    mask = f.m ^ f.points(chosen)
    omega = f.omega & mask
    classes = {min(d & mask, (d & mask) ^ omega) for d in seed}
    return len(classes) * (1 << len(chosen))


def rows_check():
    seed = sources()
    for k in [3, 4]:
        counts = Counter(coverage(seed, chosen)
                         for chosen in combinations(sorted(f.affine), k))
        print(k, "chosen, coverage and counts", dict(sorted(counts.items())))
        assert counts == ({1976: 3, 2000: 9, 2024: 18, 2040: 54}
                          if k == 3 else {2048: 126})


def rank3(matrix):
    """Integer row reduction. Keep the entries in {0, 1, 2}."""
    A = np.array(matrix, dtype=np.int16) % 3
    r = 0
    for j in range(A.shape[1]):
        nz = np.flatnonzero(A[r:, j]) + r
        if not len(nz):
            continue
        k = nz[0]
        A[[r, k]] = A[[k, r]]
        A[r] = (A[r] * A[r, j]) % 3
        rest = nz[1:]
        A[rest, j:] = (A[rest, j:] - A[rest, j, None] * A[r, j:]) % 3
        r += 1
        if r == len(A):
            break
    return r


def coordinate_checks(rows, powers):
    """Linearize [K,K^(R^j)] for skew K, then test the symmetric centralizer."""
    pairs = [(i, j) for i, j in f.pairs
             if all(((f.single[i] ^ f.single[j]) & v).bit_count() % 2 == 0 for v in rows)]
    n = len(pairs)
    K = np.zeros((n, 24, 24), dtype=np.int16)
    i, j = np.array(pairs).T
    K[np.arange(n), i, j] = 1
    K[np.arange(n), j, i] = -1
    a, b = np.triu_indices(n)
    ii, jj = np.triu_indices(24, 1)
    blocks = []
    for Q in powers[1:7]:
        F = (Q.T @ K @ Q) % 3
        # The commutator of skew matrices is the skew part AB - (AB)^T.
        # Combine both orders of the subscripts for a square-free monomial.
        products = K[a] @ F[b]
        mixed = a != b
        products[mixed] += K[b[mixed]] @ F[a[mixed]]
        blocks.append((products[:, ii, jj] - products[:, jj, ii]).T)
    linear = np.vstack(blocks)
    assert linear.shape == (1656, n*(n+1)//2)
    skew_rank = rank3(linear)
    assert skew_rank == linear.shape[1]

    diag = np.zeros((24, 24, 24), dtype=np.int16)
    k = np.arange(24)
    diag[k, k, k] = 1
    sym = np.concatenate((diag, abs(K)))
    R = powers[1]
    sym_rank = rank3((sym @ R - R @ sym).reshape(24+n, -1))
    assert sym_rank == 23+n
    return skew_rank, sym_rank


def turns():
    """Check the 13 directions on point characters and on spin blocks."""
    R = f.lattice().astype(np.int64) % 3
    powers = [np.eye(24, dtype=np.int64)]
    label = f.omega
    lines = []
    for j in range(13):
        line = {(p-j) % 13 for p in f.D}
        lines.append(line)
        shifted = label & f.m
        # On the nine affine bits, compare translations modulo complement.
        assert representative(shifted & f.omega) == representative(f.points(line & f.affine))
        assert bool(representative(shifted & f.omega)) == bool(j)
        assert ((label >> 12) & f.omega).bit_count() % 2 == 0
        for i in f.both:
            flip = f.mul(label, f.point(i)) != f.mul(f.point(i), label)
            assert flip == ((i in line) != (0 in line))
        powers.append(powers[-1] @ R % 3)
        label = f.singer(label)
    assert label == f.omega and np.array_equal(powers[0], powers[13])
    assert not (sum(powers[:13]) % 3).any()
    return lines, powers


def support(rows, seed):
    """Union of index classes reached by translations, represented as a bitset."""
    return set().union(*({representative(d ^ v) for d in seed} for v in f.span(rows)))


def two_offsets(seed):
    # Each of 255 nonzero affine offsets modulo complement is represented once.
    single = {}
    for a in range(1, 2048):
        if a & ~f.omega:
            continue
        single[a] = sum(1 << representative(d ^ a) for d in seed)
    assert len(single) == 255
    base = sum(1 << d for d in seed)
    sizes = [(base | single[a] | single[b] | single[a ^ b]).bit_count()
             for a, b in combinations(single, 2)]
    assert len(sizes) == 32385 and max(sizes) == 2024
    print("Best coverage by two affine offsets", max(sizes))


def bits(direction):
    return {p for p in f.affine if direction & f.points({p})}


def independent(rows):
    """The annihilator and each of its turns meet only at zero."""
    masks = {q for q in range(1, 4096) if q & f.omega == q
             and q.bit_count() % 2 == 0 and all((q & v).bit_count() % 2 == 0 for v in rows)}
    assert len(masks) + 1 == 2 ** (8 - len(rows))
    for q in masks:
        for j in range(1, 13):
            rot = {(p-j) % 13 for p in bits(q)}
            if rot <= f.affine and f.points(rot) in masks:
                return False
    return True


def quotient(rows):
    trivial = f.span([*rows, f.omega])
    assert len(set(trivial)) == 2 ** (len(rows) + 1)
    return {q: min(q ^ u for u in trivial)
            for q in range(4096) if q & f.omega == q}


def direction_span(rows, lines):
    moves = [f.points((lines[j] ^ lines[-j]) & f.affine) for j in range(1, 7)]
    return len(set(f.span([f.omega, *rows, *moves]))) == 512


def all_pairs(rows, lines):
    """Independent direct check on point characters, no duality argument."""
    table = quotient(rows)
    n = 2 ** (8 - len(rows))
    assert len(set(table.values())) == n
    for j in range(1, 13):
        # Each character is a 13-bit word up to complement. Set its bit 0 to 0.
        pairs = Counter()
        for q in range(4096):
            w = q << 1
            turned = ((w << j) | (w >> (13-j))) & 8191
            pairs[table[q & f.omega], table[(turned >> 1) & f.omega]] += 1
        assert len(pairs) == n*n and set(pairs.values()) == {4096 // (n*n)}
    assert direction_span(rows, lines)


def small_check(rows, powers):
    """Second check in dimension 24, using signed permutations of triples."""
    from itertools import product
    classes = {}
    for i, col in enumerate(f.single):
        key = tuple((col & v).bit_count() % 2 for v in rows)
        classes.setdefault(key, []).append(i)
    assert list(classes[(0, 0, 0)]) == [1, 4, 5]
    assert list(classes[(1, 1, 1)]) == [0, 2, 8]
    assert list(np.count_nonzero(powers[1][[1, 4, 5]], axis=1)) == [16, 7, 7]
    orbit = np.vstack([powers[j][1] for j in (1, 2, 3, 4, 6)])
    assert all(rank3(orbit[:, triple]) == 3 for triple in classes.values())

    def rotated(W):
        return np.vstack([W @ Q % 3 for Q in powers[:13]])

    def excludes(W):
        # Two images are disjoint and not orthogonal, excluding commutation.
        for Q in powers[1:7]:
            V = W @ Q % 3
            if (V @ W.T % 3).any() and rank3(np.vstack([V, W])) == 2 * len(W):
                return True
        return False

    possible = []
    basis = np.eye(24, dtype=int)
    for key, (i, j, k) in classes.items():
        for a, b in product((1, -1), repeat=2):
            W = np.array([basis[j] - a*basis[i], basis[k] - b*basis[i]])
            if rank3(rotated(W)) < 24:
                possible.append((key, W))
                assert excludes(W)
    pairs = 0
    for (first, A), (second, B) in combinations(possible, 2):
        if first == second:
            continue
        W = np.vstack([A, B])
        if rank3(rotated(W)) < 24:
            assert {first, second} == {(0, 0, 0), (1, 1, 1)}
            assert excludes(W)
            pairs += 1
    assert (len(possible), pairs) == (11, 4)
    print("Signed permutations, 11 single supports and 4 pairs all excluded")


def combined(seed, lines, powers):
    """Search cyclic orbits of three-element subsets of the nine affine points."""
    counts = [0] * 4
    winners = []
    for triple in combinations(sorted(f.affine), 3):
        rows = tuple(f.points({p*k % 13 for p in triple}) for k in (1, 3, 9))
        if rows[0] != min(rows) or len(set(f.span([*rows, f.omega]))) != 16:
            continue
        counts[0] += 1
        if any(f.code[v].bit_count() != 12 for v in f.span(rows)[1:]):
            continue
        counts[1] += 1
        assert len(support(rows, seed)) == 2048
        if not independent(rows):
            continue
        counts[2] += 1
        if not direction_span(rows, lines):
            continue
        counts[3] += 1
        winners.append(rows)
    assert counts == [18, 12, 5, 1] and len(winners) == 1
    rows, = winners
    assert [sorted(bits(v)) for v in rows] == [[4, 7, 11], [7, 8, 12], [8, 10, 11]]
    signatures = Counter(tuple((x & v).bit_count() % 2 for v in rows) for x in f.single)
    assert len(signatures) == 8 and set(signatures.values()) == {3}
    all_pairs(rows, lines)
    print("Triple orbit filters", counts, "all 1024 pairs occur four times on each turn")
    small_check(rows, powers)
    assert coordinate_checks(rows, powers) == (300, 47)
    print("Three combined operations, ranks 300 and 47")


def run():
    rows_check()
    seed = sources()
    two_offsets(seed)
    lines, powers = turns()
    combined(seed, lines, powers)
    accepted = []
    for four in combinations(sorted(f.affine), 4):
        S = set(four)
        if len({(a-b) % 13 for a in S for b in S if a != b}) != 12:
            continue
        assert all(len(S & {(a-j) % 13 for a in S}) == 1 for j in range(1, 13))
        chosen = f.affine - S
        rows = [f.points({i}) for i in sorted(chosen)]
        assert independent(rows) and len(support(rows, seed)) == 2048
        all_pairs(rows, lines)
        assert coordinate_checks(rows, powers) == (136, 39)
        accepted.append(four)
    assert len(accepted) == 9 and (2, 4, 7, 8) in accepted
    print("Five individual operations, all nine choices passed, ranks 136 and 39")


if __name__ == "__main__":
    run()
