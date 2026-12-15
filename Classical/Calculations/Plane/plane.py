# SPDX-License-Identifier: Apache-2.0
"""Recover the Singer cycle, multiplier and auxiliary word by a finite search.

Optional discovery aid. The independent verification is certificate.py.
"""
from collections import deque
from certificate import (N, A, C, all_cycles, check_action, times, inverse,
                         power, conj, t, h, a)

def cycle_from_vertices(vertices):
    p = [min(vertices)]
    while len(p)<12:
        p.append(min(A[p[-1]] & vertices - set(p)))
    return tuple(p)

def rotate(c):
    """Extend a two-step cycle rotation by matching neighbors."""
    c_set = set(c)
    r = {v:c[(i+2)%12] for i,v in enumerate(c)}
    attachments = {v:frozenset(A[v]&c_set) for v in N if v not in c_set}
    by_pattern = {d:v for v,d in attachments.items() if d}
    for v,d in attachments.items():
        r[v] = by_pattern[frozenset(r[u] for u in d)] if d else v
    p = tuple(r[v] for v in N)
    check_action(p)
    return p

solutions = []
for c in sorted(map(cycle_from_vertices, all_cycles)):
    r = rotate(c)
    for j in (1,-1):
        q = power(r, j)
        if times(conj(q,h),inverse(q)) == t:
            print("Candidate", c, j)
            solutions.append((c, j, q))
assert solutions[0] == (C, 1, a)

# Breadth-first search for words lifting the multiplier and an inverter.
e = tuple(N)
b = times(power(t,-7),a)
generators = dict(a=a, A=inverse(a), t=t, T=inverse(t))
queue = deque([e])
words = {e:''}
z = None
while queue:
    p = queue.popleft()
    if z is None and conj(h,p)==inverse(h) and conj(b,p)==times(h,h,b):
        z = p
    if z is not None and h in words:
        break
    for k,g in generators.items():
        w = times(p,g)
        if w not in words:
            words[w] = words[p]+k
            queue.append(w)
assert z is not None and h in words
print("Multiplier",words[h],"inverter",words[z])
