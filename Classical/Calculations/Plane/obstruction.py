# SPDX-License-Identifier: Apache-2.0
"""Checks for Obstruction.md. Run with fromflag.py and NumPy."""
import numpy as np

import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")

V = range(13)
lines = [{(i+a) % 13 for i in f.D} for a in V]
A = np.array([[int(i in line) for line in lines] for i in V])
assert (A @ A.T == 3*np.eye(13)+1).all()
I = np.eye(26, dtype=np.int64)
gram = 2*I - np.block([[np.zeros_like(A), A], [A.T, np.zeros_like(A)]])
switch = [I-np.outer(col, e) for col, e in zip(gram, I)]
for i, M in enumerate(switch):
    assert not ((M@M-I) % 3).any()
    assert not ((M@gram@M.T-gram) % 3).any()
    for j in range(i):
        N = switch[j]
        power = 3 if gram[i,j] else 2
        assert not ((np.linalg.matrix_power(M @ N, power) - I) % 3).any()

for o, line in enumerate(lines):
    delta = 2*I[13+o] + I[sorted(line)].sum(axis=0)
    assert (delta @ gram % 3).any()
    for i in line:
        a, b, c = sorted(line-{i})
        M = switch[a] @ switch[13+o] @ switch[b] @ switch[c]
        star = np.linalg.matrix_power(M, 3) % 3
        assert not ((star[i]-2*delta+I[i]) % 3).any()
        comm = star @ switch[i] @ star @ switch[i]
        assert not ((comm[:13]-I[:13]-np.outer(I[i,:13], 4*delta)) % 3).any()


def readings(q, generators):
    return {i for i in V if f.mul(q, generators(i)) != f.mul(generators(i), q)}


allowed = {1, *[i for o, line in enumerate(lines) if 1 in line for i in line-{o}]}
assert set(V)-allowed == {0, 5, 11}
count = 0
for q, *_ in f.short:
    if readings(q, f.point) == {1}:
        count += 1
        negatives = readings(q, f.star)
        assert 1 not in negatives and negatives & allowed
assert count == 84
print("All incidence relations and 52 witness formulas passed.")
print("The 84 short labels exclude an even reflection copy.")
