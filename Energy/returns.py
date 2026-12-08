"""Independent arithmetic check for Return.md. Run with Python 3.9 or later."""

from math import comb, factorial, lcm

from check import primitive_sum, quartic, spectra


def signed_lines(blocks, k):
    """Signed count predicted by moments, using one vector per line."""
    # Power traces of A = (g^k + g^(-k))/2, multiplied by 2^j.
    def trace(j):
        return sum(comb(j, i) * sum(primitive_sum(d, k*(j-2*i)) for d in blocks)
                   for i in range(j+1))

    # Scaled spherical moments. The factor 2^j is still present.
    moments = [1]
    for n in range(1, 6):
        moments.append(sum(2**(j-1) * factorial(n-1)//factorial(n-j)
                           * moments[n-j] * trace(j) for j in range(1, n+1)))
    score = 6*moments[5] - 7200*moments[3] + 1048320*moments[1]
    count, remainder = divmod(score, 32*720)
    if remainder:
        raise ArithmeticError((blocks, k, score))
    return count


def main():
    total = primitive = excluded = last = 0
    for blocks in spectra():
        total += 1
        n = lcm(*blocks)
        if n in blocks:
            primitive += 1
            continue
        if any(quartic(blocks, k, sign) < 0 for k in range(1, n+1)
               if n % k == 0 for sign in (1, -1)):
            excluded += 1
            continue
        first, second = (signed_lines(blocks, k) for k in (1, 2))
        if 4 in blocks or first + second == 0:
            raise ArithmeticError(f"Unresolved spectrum {blocks}")
        print(n, blocks, first, second)
        last += 1
    print(f"{total} spectra, {primitive} contain their period, "
          f"{excluded} excluded by degree four, {last} by degree five.")


if __name__ == "__main__":
    main()
