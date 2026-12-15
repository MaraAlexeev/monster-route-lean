# SPDX-License-Identifier: Apache-2.0
"""Verify both orbit counts using explicit transport words.

Requires Python 3, numpy and mmgroup 1.0.8. See Action.md for hypotheses.
"""
from collections import defaultdict, deque
from importlib.metadata import version
import json
from pathlib import Path
import numpy as np
from mmgroup import MM0, MMV, XLeech2
from mmgroup.mm_op import mm_aux_index_extern_to_sparse as sparse
from mmgroup.mm_op import mm_aux_index_sparse_to_leech as leech
from first import first_sizes

if not __debug__:
    raise RuntimeError("Enable Python assertions")
assert version("mmgroup") == "1.0.8"
data = json.loads(Path(__file__).with_name("transports.json").read_text())

# Compare against Höhn–Seysen Table 1 after independently computing the sizes.
published = {
    "2A": 196560, "2B": 11935123200, "4A": 1630347264000,
    "4B": 1466587938816000, "4C": 6599645724672000,
    "6A": 1896194506752000, "6C": 438020931059712000,
    "8B": 8601138282627072000, "6F": 1501786049347584000,
    "10A": 786389785840189440, "10B": 37845008443559116800,
    "12C": 48057153579122688000,
}
fingerprints = [4, 64, 52, 29, 24, 39, 32, 87, 22, 88, 118, 126]
assert len(set(fingerprints)) == len(published) == 12
assert set(published) == set(data["reps"]) == set(data["stabs"])


def word(s, local=False):
    # d,x,y,p and l (=xi) belong to G. Only t (=tau) can leave G.
    assert s.startswith("M<") and s.endswith(">")
    if s != "M<1>":
        for atom in s[2:-1].split("*"):
            assert atom[0] in ("dxypl" if local else "dxyplt")
            assert atom[1] == "_"
    return MM0(s)


L = np.empty((98280, 24), dtype=np.int32)
for i, row in enumerate(L):
    leech(sparse(300 + i), row)
assert (np.sum(L * L, axis=1) == 32).all()
beta = XLeech2("short", 5)
P = MMV(127)("Axis", beta)
N = MMV(127)("Axis", -beta)
assert P == MMV(127)("I", 3, 2)
representatives = {k: P * word(s) for k, s in data["reps"].items()}
sizes = first_sizes(P, representatives, word)
assert sizes == published
print("First orbit", sum(sizes.values()))
seeds = defaultdict(set)

# (P,N) * a * b = (P * b, rep), with b in G.
for label, (a, b) in data["routes"].items():
    k = label[:-1]
    a, b = word(a), word(b, local=True)
    assert P * a == P
    assert N * a * b == representatives[k]
    x = beta * b
    assert P * b == MMV(127)("Axis", x)
    seeds[k].add(int(x.value))

incidences = 0
for k, fingerprint in zip(published, fingerprints):
    v = representatives[k]
    A = np.asarray(v["A"], dtype=np.int32)
    assert (A @ A).trace() % 127 == fingerprint
    coeffs = v.as_bytes()[300:98580].astype(np.int32)
    quadratic = np.sum((L @ A) * L, axis=1)
    n = sum(int(np.count_nonzero((quadratic + s * coeffs) % 127 == 0))
            for s in (-32, 32))

    # Distinct signed labels give certified orthogonal partners.
    # Equality of counts suffices, independent of how the two signs are ordered.
    gens = [word(s, local=True) for s in data["stabs"][k]]
    assert all(v * g == v for g in gens)
    seen = set(seeds[k])
    queue = deque(seen)
    while queue:
        x = XLeech2(queue.popleft())
        for g in gens:
            y = int((x * g).value)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    assert len(seen) == n
    print(k, "upper", n, "certified", len(seen))
    incidences += n * sizes[k]

count, remainder = divmod(incidences, 196560)
assert remainder == 0 and count == 11707448673375
pair_fixer, remainder = divmod(8292375 * 2**36 * 244823040, 196560)
assert remainder == 0 and pair_fixer == 709767191322427392000
order = sum(sizes.values()) * count * pair_fixer
assert order == 808017424794512875886459904961710757005754368000000000
print("Second orbit", count, "order", order)
