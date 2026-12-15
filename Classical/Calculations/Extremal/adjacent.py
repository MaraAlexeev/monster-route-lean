# SPDX-License-Identifier: Apache-2.0
"""Check the coefficient identities in Recursion.md, not the VOA existence question."""
from collections import Counter
from math import comb


def bin2(i):
    return i*(i-1)//2


def bin3(i):
    return (i**3-i)//6


def linear(k, i, j):
    """Expand [L_k,D(i,j)] ignoring E terms. C records the FIRST index."""
    direct = Counter()
    for m, n, sign in ((i, j, 1), (i-1, j+1, -1)):
        direct[m+k] += sign*(k-m)
        direct[m] += sign*(k-n)
    if k == -1:
        weights = {i-1: -i, i: -j-1}
    elif k == -2:
        weights = {i-2: -1-i, i-1: 1, i: -2-j}
    elif k == 1:
        weights = {i+1: 1-i, i: -j}
    else:
        raise ValueError(k)
    for m, c in weights.items():
        direct[m] -= c
        direct[m-1] += c
    assert not any(direct.values())
    assert sum(weights.values()) == k-i-j
    if k+i+j == 0:
        assert sum(c*bin2(m) for m,c in weights.items()) == 2*bin3(k)


def check():
    # Degrees at most three in the two indices, or in i on the central line.
    for k in [-2,-1,1]:
        for i in range(-5,6):
            linear(k, i, -k-i)
            for j in range(-5,6):
                linear(k, i, j)
    for i in range(-6,7):
        assert bin3(i) - bin3(i-1) == bin2(i) == bin2(1-i)
        for j in range(5):
            assert sum((-1)**t*comb(4,t)*bin3(i+t+j) for t in range(5)) == 0
    assert 2*141*104 == 52*564
    print('Covariance, central terms, fourth differences and trace factor passed.')


if __name__ == '__main__':
    assert __debug__
    check()
