# SPDX-License-Identifier: Apache-2.0
"""A 13-switch certificate. No search, input files or packages required.

Each signed number between words inserts a fourth power on one of the
three indicated hexagons, inverted for a negative number. Delete these
powers and the remaining word cancels freely. Keep them and the first
half-path root moves to the second half-path root.

Regard the word as one conjugator in the Coxeter group before imposing
the three relations. Equality of root reflections follows either by
faithfulness of its geometric representation, or by the elementary
descent argument in TriangleCertificate.md.
"""
from functools import lru_cache

certificate = """
78675 3 57687c284c501678431 1 1348c08c70238675 -3 576832068520 -1 0251c075 3
570c1867c80c76105c40c456c45067584170c681c075 -3 570c1520 1 025860238675 3
5768320c071c8120 -1 0218c483c436 3 634265457831 -1 13875130 -3 0465 1
564314562c3576027861304178c2730c83 1 38c78675 -3 57687037286520 -1
02568c871c078675 3 576870c402c45431 -1 134543564310 3 01375831 1 13824375 -3
57342574653c231687254c780 1 087b03ba7450ab120 -1 021bac430c43a2382439b0c2914c83 -1
38c98a9b -2 b9a894192a8b4231 1 1324b3c49b 2 b94c38ac0b9342819a82c1ba09b0219b 2
b91208 1 8b9134 -2 4310ab10b0 -1 0b0c240c498a9b -2 b9a894c398c8ab4231 -1
1324ba8291498a9b 2 b9a89c83 1 38c4192c893048a9132a41c9b2ab0310ab31 1 13ba04 2
413b98 -1 89b0ba201a -2 a10b9c1434c034c0547bc9014c0103c75436 3 634265457831 -1
13875130 -3 0465 1 56431456257c30621768304178c2730c83 1 38c78675 -3 57687037286520
-1 02568c871c078675 3 576870c402c45431 -1 134543564310 3 01375831 1 13824375 -3
57342574653c238670215874c681c075 -3 570c1520 1 02586273078675 3 57687c83 -1
38c0372c478512012610c41096530 -1 0356cbab30b654c082c98a9b -2 b9a89
""".split()
hexagons = ('01234c', '0ba98c', '45678c')
switches = '0123456789abc'


def require(condition):
    if not condition:
        raise ValueError("certificate failed")


def expand():
    letters = []
    residual = []
    for i, token in enumerate(certificate):
        if i % 2:
            n = int(token)
            require(1 <= abs(n) <= 3)
            h = hexagons[abs(n)-1]
            r = ''.join(h[j] for j in (0, 5, 2, 1, 4, 3)) * 4
            letters.extend(r if n > 0 else reversed(r))
        else:
            letters.extend(token)
            for c in token:
                if residual and residual[-1] == c:
                    residual.pop()
                else:
                    residual.append(c)
    require(not residual)
    return letters


def reflect(v, letter):
    i = int(letter, 16)
    x = list(v)
    if i == 12:
        x[i] = v[0] + v[4] + v[8] - v[i]
    else:
        x[i] = v[(i-1) % 12] + v[(i+1) % 12] - v[i]
        if i in (0, 4, 8):
            x[i] += v[12]
    return tuple(x)


@lru_cache(None)
def descend(v):
    require(sum(v) > 0 and min(v) >= 0)
    if sum(v) == 1:
        return
    found = False
    for c in switches:
        w = reflect(v, c)
        if sum(w) < sum(v):
            found = True
            descend(w)
    require(found)


def main():
    word = expand()
    v = (0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0)
    descend(v)
    max_height = sum(v)
    for c in word:
        v = reflect(v, c)
        descend(v)
        max_height = max(max_height, sum(v))
    require(v == (1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0))
    print(len(certificate)//2, "relators,", len(word), "letters, height", max_height)
    print(descend.cache_info().currsize, "vectors checked. Half-swap equality verified.")


if __name__ == '__main__':
    main()
