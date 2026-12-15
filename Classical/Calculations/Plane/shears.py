# SPDX-License-Identifier: Apache-2.0
"""A restricted uniqueness test, using one short label and local signs."""
from functools import reduce
from fromflag import (affine, both, code, D, index, infty, m, mul, omega, on,
                      pauli, point, points, short, singer, span, star, Z)


def orbit(i, j):
    if i in infty and j in infty:
        return 1
    if i in infty or j in infty:
        return 2
    return 4 if on(i) & on(j) & infty else 8


def candidate(mask, k):
    """Swap phase and translation on indices outside mask. Add four switches."""
    def pack(u, v):
        a = (u & mask) | (v & (m ^ mask))
        b = (v & mask) | (u & (m ^ mask))
        return a | (b << 12)

    rows = [points(j for j in both if i != j and k & orbit(i,j)) for i in both]
    B = span(rows)

    def move(x):
        y = pack(x & m, (x >> 12) & m)
        u, v = y & m, y >> 12
        u ^= B[v]
        u = (u >> 1) ^ ((u.bit_count() & 1) << 11)
        v = (v >> 1) ^ ((v & 1) * m)
        return pack(u ^ B[v], v)

    p = [0] + [pack(1 << i, 0) for i in range(12)]
    s = [0] + [pack(rows[i], 1 << i) for i in range(12)]
    return move, p, s


# Signed basis state (W=0, M=1, N=2, word index modulo Omega, sign bit).
# The tensor coordinate P1 stays fixed. X is denoted by None.
X = None
probe = (1, 0, 0)


def apply(word):
    f, d, s = probe
    for op in word:
        i = code[d] & 1
        t = (code[d].bit_count() // 4) & 1
        if op is X:
            s ^= (t, t ^ i, i)[f]
            f = (f+1) % 3
            continue
        a, b = op & m, (op >> 12) & m
        if f == 0:
            w = pauli(d ^ (omega if i ^ t else 0), 1)
            s ^= (mul(op, w) ^ mul(w, op)) // Z
        else:
            d ^= a
            s ^= (op // Z) ^ ((b & d).bit_count() & 1)
            if (b & omega).bit_count() & 1:
                f = 3-f
            if d > (d ^ omega):
                d ^= omega
                s ^= int(f == 2)
    return f, d, s


def signs(p, s):
    for neg_p in range(4):
        for neg_s in range(4):
            P, S = p.copy(), s.copy()
            for i in both:
                bit = 1 if i in infty else 2
                if neg_p & bit:
                    P[i] ^= Z
                if neg_s & bit:
                    S[i] ^= Z
            S[0] = reduce(mul, S)
            if apply([P[2], X]*2) != probe:
                continue
            for i in sorted(D):
                a, b, c = sorted(D-{i})
                if apply([P[a], X, P[b], P[c]]*3) != apply([S[i]]):
                    break
            else:
                yield neg_p, neg_s, P, S


def main():
    sample, = [r[0] for r in short if r[1:] == ('pair', 0, 1, 2)]
    passing, signed = [], []
    I = points(infty)
    for mask in (0, I, points(affine), m):
        for k in range(16):
            move, p, s = candidate(mask, k)
            if move(sample) not in index:
                continue
            passing.append((mask, k))
            assert all(move(1 << i) == singer(1 << i) % Z for i in range(24))
            for a,b,P,S in signs(p,s):
                signed.append((mask, k, a, b))
                assert all(S[i] == star(i) for i in range(13))
                assert all(P[i] == point(i) ^ (Z if a and i in infty else 0)
                           for i in range(13))
    print("Pass one short-label test", passing)
    print("Also pass the sign probes", signed)
    assert passing == [(I,4), (I,11)]
    assert signed == [(I,4,0,0), (I,4,1,0)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
