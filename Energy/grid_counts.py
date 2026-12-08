"""Count formal spectra at each step of the gapless-level argument."""

from collections import Counter
from math import lcm

from check import quartic, reaches_one, spectra, units


def classify(ds):
    n = lcm(*ds)
    ticks = [r*(n//d) for d in ds for r in units[d]]
    a, rem = divmod(sum(t*(n-t) for t in ticks), 4*n)
    if rem:
        return "nonintegral n*h"
    if a <= n and reaches_one(n-a, set(ticks)):
        return "weight one occurs"
    # This is precisely the sufficient test used by the Lean checker.
    if n < a <= min(n+5, 2*n) and n <= 78 and 1 in ticks:
        return "already meets the bounds"
    for k in range(1, n+1):
        if n % k == 0 and any(quartic(ds, k, z) < 0 for z in (1, -1)):
            return "impossible shell moment"
    raise ArithmeticError(f"Unresolved spectrum {ds}")


if __name__ == "__main__":
    counts = Counter(classify(ds) for ds in spectra())
    for name, count in sorted(counts.items()):
        print(f"{count:6d}  {name}")
    print(f"{sum(counts.values()):6d}  total spectra")
