# SPDX-License-Identifier: Apache-2.0
"""Check the signed coordinate actions in SignLift.md with NumPy."""
import numpy as np
import fromflag as f
import sys
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

bits = np.array([i.bit_count() & 1 for i in range(4096)], dtype=np.int32)
labels = np.array([row[0] for row in f.short],dtype=np.int32)
lookup = np.full(1<<24, -1, dtype=np.int32)
lookup[labels] = np.arange(len(labels))
def signed(x):
    return 1-2*(x&1)

def transform(e, a, b, theta_e, lam):
    p = bits[b & f.omega]
    t = bits[b & e]
    return ((a ^ (p*e) ^ (t*f.omega)) | ((b^lam[a])<<12)), signed(theta_e[a] ^ (p*t))

def check(e):
    F = np.array([((f.code[d]&f.code[e]).bit_count()//2)&1 for d in range(4096)])
    assert np.array_equal(F, bits[np.array(f.theta)&e])
    lam = np.array([f.dual(f.code[d] & f.code[e]) for d in range(4096)])
    # The conjugated signed short representatives, computed in the binary lift.
    output, sign = transform(e, labels&f.m, labels>>12, F, lam)
    ix = lookup[output]
    assert np.array_equal(np.sort(ix), np.arange(len(labels)))
    # Directly compare the three-cycle computation on the W and pair labels.
    start = 98280-49152
    I, J = np.array(f.pairs).T
    eta = ((f.code[e] >> I) ^ (f.code[e] >> J))&1
    assert np.array_equal(ix[:276],np.arange(276)+eta*276)
    assert np.array_equal(ix[276:552],np.arange(276)+(1-eta)*276)
    assert np.all(sign[:552]==1)
    rep = np.asarray(f.representatives)
    new_rep = np.minimum(rep^e, rep^e^f.omega)
    assert np.array_equal(rep,np.arange(2048))
    positions = start + 24*new_rep[:,None]+np.arange(24)
    assert np.array_equal(ix[start:], positions.ravel())
    assert np.all(sign[start:].reshape(-1,24)==signed(f.code[e]>>np.arange(24)))
    # For each of the 759 octads, compare all 64 actual conjugated basis vectors.
    # The diagonal sign pattern determines the whole block, so cache the matrix.
    k = [j|((j.bit_count()&1)<<6) for j in range(64)]
    x = -signed(np.array([[(i&j).bit_count()+i.bit_count()//2 for j in k] for i in k]))
    t = signed(bits[(labels>>12)&e])
    cache = {}
    for j in range(759):
        off = 552+64*j
        sl = slice(off,off+64)
        key = t[sl].tobytes()
        if key not in cache:
            cache[key] = (((x@x)%3 * t[sl])@x)%3
        mat = cache[key]
        assert np.all((mat!=0).sum(axis=1)==1)
        assert np.array_equal(ix[sl],off+(mat!=0).argmax(axis=1))
        assert np.array_equal(mat.sum(axis=1),sign[sl]%3)

if __name__=='__main__':
    for i in range(12):
        check(1<<i)
    print("All 12 x 98280 signed short-label images verified.")
