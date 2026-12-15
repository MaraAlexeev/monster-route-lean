# SPDX-License-Identifier: Apache-2.0
"""Recover the first orbit table via type-4 vectors and detailed balance."""
from collections import Counter
from pathlib import Path
import json
import numpy as np
from mmgroup import Cocode, MM0, XLeech2


def local_checks(gens):
    omega = XLeech2(0x800000)
    mask = 0xffffff
    basis, todo = {}, [omega]
    while todo:
        x = todo.pop()
        v = int(x.value) & mask
        while v:
            j = v.bit_length()
            if j in basis:
                v ^= basis[j]
            else:
                basis[j] = v
                todo.extend(x * g for g in gens)
                break
    assert len(basis) == 24
    start = XLeech2("short", 5)
    seen, todo = {int(start.value)}, [start]
    while todo:
        x = todo.pop()
        for g in gens:
            y = x * g
            if int(y.value) not in seen:
                seen.add(int(y.value))
                todo.append(y)
    assert len(seen) == 196560
    xi = MM0("l", 1)
    a = xi * MM0("y", 0x200) * xi**-1
    b = xi * MM0("y", 0x400) * xi**-1
    assert (omega * a).value & mask == omega.value
    assert start.value == Cocode([2, 3]).ord == 0x200
    assert (start * a).value & mask == 0x800000 ^ Cocode([0, 1]).ord == 0x800600
    assert (omega * b).value & mask == (omega * xi).value & mask == 0x400
    print("Frame orbit rank", len(basis), "signed short orbit", len(seen))


def tables(g):
    # Three byte lookups evaluate a linear action modulo the central sign.
    rows = [(XLeech2(1 << j) * g).value & 0xffffff for j in range(24)]
    assert rows == list(g.as_compressed_Co1_bitmatrix())
    table = np.zeros((3, 256), dtype=np.uint32)
    for index, col in enumerate(table):
        for j in range(8):
            col[1 << j:2 << j] = col[:1 << j] ^ rows[8 * index + j]
    return table


def orbit(root, gens, seen):
    assert 0 <= root < 2**24 and not seen[root]
    seen[root] = True
    frontier = np.array([root], dtype=np.uint32)
    size = 0
    while len(frontier):
        size += len(frontier)
        new = []
        for a, b, c in gens:
            image = a[frontier & 255] ^ b[(frontier >> 8) & 255] ^ c[frontier >> 16]
            # Each generator permutes the binary vectors, so a single image
            # has distinct entries. Mark now to avoid repeats across generators.
            fresh = image[~seen[image]]
            seen[fresh] = True
            new.append(fresh)
        frontier = np.concatenate(new)
    return size


def first_sizes(P, representatives, word):
    cert = json.loads(Path(__file__).with_name("first.json").read_text())
    assert set(cert) == set(representatives)
    assert representatives["2A"] == P
    local_checks([word(w, local=True) for k in ["2A", "2B"]
                  for w in cert[k]["g"][:2]])
    transition = {}
    for label, r in representatives.items():
        ci = cert[label]
        gens = [word(w, local=True) for w in ci["g"]]
        assert all(r * g == r for g in gens)
        masks = [tables(g) for g in gens]
        seen = np.zeros(2**24, dtype=bool)
        row = Counter()
        for root, transporter, i, a, j, b in ci["paths"]:
            g = word(transporter, local=True)
            assert (XLeech2(root) * g).value & 0xffffff == 0x800000
            size = orbit(root, masks, seen)
            rg = r * g
            for e, target, w in [(1, i, a), (2, j, b)]:
                assert rg * MM0("t", e) * word(w, local=True) == representatives[target]
                row[target] += size
        assert int(seen.sum()) == 8292375 and sum(row.values()) == 16584750
        transition[label] = row
        print(label, "covered by", len(ci["paths"]), "type-4 orbits", flush=True)
    # Reversing the two possible directions of triality pairs all incidences.
    sizes = {"2A": 196560}
    queue = ["2A"]
    while queue:
        i = queue.pop()
        for j, n in transition[i].items():
            assert transition[j][i] > 0
            q, r = divmod(sizes[i] * n, transition[j][i])
            assert r == 0
            if j not in sizes:
                sizes[j] = q
                queue.append(j)
            assert sizes[j] == q
    assert set(sizes) == set(representatives)
    return sizes
