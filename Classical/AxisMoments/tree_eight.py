# SPDX-License-Identifier: Apache-2.0
"""Ordered primary cubic diagrams, projected to automorphisms of the complete
rooted binary tree of height three. See ../Notes/OneEnd.md for the application."""
from ordered_six import (mean, chi, matchings, parse, symmetries, diagrams,
                         calibrate, theta, eliminate, prime)
from next_moments import additional
from molien import power
from calibrate18 import calibrate18
from math import factorial, isqrt
from itertools import permutations


def dimension():
    # Character of Sym^2 Sym^2 Sym^2 P. Use exact integers throughout.
    v = chi
    for _ in range(3):
        assert all((a*a + v[j]) % 2 == 0 for a, j in zip(v, power[2]))
        v = [(a*a + v[j])//2 for a, j in zip(v, power[2])]
    return mean(v)


def tree(p):
    # The tree is unordered at each branch.
    v = list(p)
    while len(v) > 1:
        v = [tuple(sorted(v[i:i+2])) for i in range(0, len(v), 2)]
    return v[0]


def labels():
    # Orbit number of each labeling under swaps on the rooted tree.
    lookup, representatives, codes = {}, [], {}
    for p in permutations(range(8)):
        t = tree(p)
        if t not in codes:
            codes[t] = len(codes)
            representatives.append(p)
        lookup[p] = codes[t]
    assert len(representatives) == 315 and len(lookup) == 40320
    return representatives, lookup


def action(p, masks, lookup):
    # Apply a permutation of a diagram's ports to every tree labeling.
    return [lookup[(p[a],p[b],p[c],p[d],p[e],p[f],p[g],p[h])]
            for a,b,c,d,e,f,g,h in masks]


def compute(words):
    masks, lookup = labels()
    reps = {}
    count = 0
    for w in words:
        syms = [action(p, masks, lookup) for p in symmetries(w)]
        r = {}
        for i in range(len(masks)):
            if i not in r:
                for h in syms:
                    r[h[i]] = count
                count += 1
        reps[w] = [r[i] for i in range(len(masks))]
        print("Columns", w, len(set(r.values())), count, flush=True)
    gram = [[0]*count for _ in range(count)]
    for j, w in enumerate(words):
        if j==len(words)-1: break
        for z in words[j:]:
            mass = 0
            left, right = reps[w], reps[z]
            for p, mult, v in matchings(w, z):
                mass += mult
                value = mult*v % prime
                if not value:
                    continue
                # All pairs of tree labelings related by this matching.
                for i, b in zip(action(p, masks, lookup), right):
                    gram[left[i]][b] += value
            assert mass == factorial(8)
            if w != z:
                for a in set(left):
                    for b in set(right):
                        gram[b][a] = gram[a][b]
        print('Matched', j+1, w, flush=True)
    return gram,len(set(reps[words[-1]])),reps[words[-1]]



def sections(masks, ids):
    # Partition theta(2,3,3) into two arms. Each half has four labeled leaves
    # with a pairing (orbits under swapping the two pairs and within each).
    out = {}
    for m, number in zip(masks, ids):
        for A,B in [(m[:4],m[4:]), (m[4:],m[:4])]:
            paths = ((0,1),(2,3,4),(5,6,7))
            if not all(all(i-1 in A for i in seq[1:] if i in A) for seq in paths):
                continue
            def half(S, paths):
                vals = [tuple(v for v in path if v in S) for path in paths]
                flat = sum(vals, ())
                indices = [flat.index(v) for v in S]
                return tuple(map(len,vals)), tree(indices)
            a = half(A, paths)
            b = half(B, [p[::-1] for p in paths])
            out.setdefault(number,(a,b))
    return out


def complete(G, k, ids):
    from ordered_six import six_basis, arm, label, weighted, close
    from functools import lru_cache
    from collections import Counter
    graphs, I = six_basis()
    reps, _ = labels()
    sec = sections(reps, ids)
    print("Cut columns", len(sec), flush=True)
    size = Counter(ids)
    basis = [label(g, range(40,46), 10) for g in graphs]

    @lru_cache(None)
    def profile(a,c):
        la, ha = a
        lc, hc = c
        pairs = [p for p in permutations(range(4))
                 if tree([p[i] for group in hc for i in group]) == ha]
        assert len(pairs) == 8
        left = label(arm(la),list(range(30,34))+[40,41,42])
        both = [left+label(arm(lc),[30+i for i in p]+[43,44,45],5)
                for p in pairs]
        return [sum(close(s+g) for s in both)%prime for g in basis]

    for r,(a,b) in sec.items():
        for s,(c,d) in sec.items():
            if s>r:continue
            v = weighted(profile(a,c),I,profile(b,d))
            v += weighted(profile(a,d),I,profile(b,c))
            G[r][s] = G[s][r] = size[r]*size[s]*v % prime
        print('Profile cache',profile.cache_info(),flush=True)
    idx = list(range(len(G)-k)) + list(sec)
    return [[G[i][j] for j in idx] for i in idx]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert all(prime % i for i in range(2, isqrt(prime)+1))
    print("Reference dimension", dimension())
    for i in (14,16):
        calibrate(i)
    calibrate18()
    print("Calibrated through 18", flush=True)
    key = 'xxxxxxxx233'
    additional[key] = (theta((2,3,3)),10,None)
    words = sorted(diagrams(8), key=lambda w:-len(symmetries(w))) + [key]
    gram,k,ids = compute(words)
    assert len(gram) == 814 and k == 96 and dimension() == 424
    rank = eliminate([r[:-k] for r in gram[:-k]])
    print("Short rank", rank, "of", dimension(), flush=True)
    assert rank == 413
    final = complete(gram,k,ids)
    rank = eliminate(final)
    print("Columns",len(final),"rank",rank,"target",dimension(),flush=True)
    assert len(final)==745 and rank==dimension()


if __name__ == "__main__":
    main()
