# SPDX-License-Identifier: Apache-2.0
"""One overlap and two traces used in FrameTest.md. NumPy only."""
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")


def run():
    classes = {min(d, d ^ f.omega) for d in f.octads}
    assert len(classes) == 759 and 0 not in classes
    print("Exceptional classes including zero", len(classes) + 1)

    # S uses right actions. Each output of spin() is a Walsh sum of
    # integers bounded in absolute value by 64 before reduction here.
    n = np.zeros((4096, 1), dtype=np.float32)
    n[0, 0], n[f.omega, 0] = 1, -1
    u = f.spin()(n)
    entries = int(u[0, 0]), int(u[f.omega, 0])
    assert entries == (-1, 1)
    assert (entries[0] - entries[1]) % 3 == 1
    print("N_0 spin image at zero and Omega", entries, "unnormalized overlap 1 mod 3")

    r = f.singer(f.omega)
    q = f.omega
    for _ in range(12):
        q = f.singer(q)
    assert f.singer(q) == f.omega
    assert (r & f.m, q & f.m) == (1656, 522)
    traces = []
    for g in (r, q):
        a = g & f.m
        short = [f.pauli(0, 1 << i) for i in range(24)]
        signs = [(f.mul(g, h) ^ f.mul(h, g)) // f.Z for h in short]
        assert signs == [(f.code[a] >> i) & 1 for i in range(24)]
        traces.append(24 - 2 * sum(signs))
    assert traces == [8, -8] and (traces[0] - traces[1]) % 3
    print("Traces on W_0", *traces, "(different modulo 3)")


if __name__ == "__main__":
    run()
