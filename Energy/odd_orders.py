"""Reproduce the arithmetic in OddLeech.md independently of Lean."""
from math import lcm

from check import spectra, units
from returns import signed_lines


def main():
    odd = full = eligible = 0
    kept = []
    for ds in spectra():
        n = lcm(*ds)
        if n % 2 == 0:
            continue
        odd += 1
        if n not in ds:
            continue
        full += 1
        angles = [j * (n // d) for d in ds for j in units[d]]
        a, remainder = divmod(sum(t * (n-t) for t in angles), 4*n)
        if remainder or a <= n:
            continue
        eligible += 1
        scores = tuple(signed_lines(ds, k) for k in (1, 2))
        if sum(scores):
            print("Excluded", n, ds, "excess", a-n, "scores", scores)
            continue
        if a != n+1:
            raise ArithmeticError((ds, a))
        kept.append((n, ds))
    print(odd, "odd,", full, "full period,", eligible, "eligible by energy")
    for n, ds in sorted(kept):
        print(n, ds)
    if sorted(n for n, _ in kept) != [3, 5, 7, 9, 13, 15, 21, 25, 33]:
        raise ArithmeticError(kept)


if __name__ == "__main__":
    main()
