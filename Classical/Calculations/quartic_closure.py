# SPDX-License-Identifier: Apache-2.0
"""All square forests for QuarticClosure.md §6, in sixteenths of a degree."""
from math import comb


def partitions(total, parts, minimum=2):
    """All nondecreasing lists of 'parts' integers >= minimum summing to total."""
    if parts == 1:
        if total >= minimum:
            yield (total,)
        return
    for d in range(minimum, 1 + total // parts):
        for rest in partitions(total - d, parts - 1, d):
            yield (d,) + rest


def degree(t, sizes):
    """Least upper bound among the indicated tests with <=13 fixed marks."""
    best = {0: 16 * (104 - 2 * t)}
    for d in sizes:
        h = max(2, 16 - 2 * d)
        updated = {}
        for k in range(d + 1):
            pairs = k // 2 if h > 4 else 0
            inside = 8 * k + (4 - h) * (comb(k, 2) + 7 * pairs)
            for used, prior in best.items():
                value = prior + inside + used * k
                r = used + k
                updated[r] = min(value, updated.get(r, value))
        best = updated
    return min(value for r, value in best.items() if 34 - t - r <= 13)


def main():
    counts, maxima = [], []
    for t in range(2, 17):
        values = [degree(t, sizes) for sizes in partitions(34 - t, 17 - t)]
        counts.append(len(values))
        maxima.append(max(values))
    print("Shape counts by t", counts)
    print("Worst upper degrees, scaled by 16", maxima)
    assert max(maxima) < 16 * 81


if __name__ == "__main__":
    main()
