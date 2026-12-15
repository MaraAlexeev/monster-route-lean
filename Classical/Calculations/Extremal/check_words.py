# SPDX-License-Identifier: Apache-2.0
"""Check scalar pairing identities in the span of the allowed adjacent relations.

Exact arithmetic on free operator words of length at most three. No VOA package,
candidate multiplication table, or manually selected list of cancellations.
"""

from fractions import Fraction
from itertools import permutations, product


def mul(x, y):
    """Weight-two product coefficient and label, w denoting omega."""
    if x == "w" or y == "w":
        return 2, y if x == "w" else x
    if len(x) == len(y) == 1:
        return 1, "".join(sorted(x + y))
    return 1, ".".join(sorted((x, y)))


def metric(x, y):
    """Canonical scalar using invariance, including (omega,xy)=2(x,y)."""
    if x == y == "w":
        return 12, ""
    if (x == "w" or y == "w") and len(x + y) == 3:
        return 2, "".join(sorted((x + y).replace("w", "")))
    return 1, "".join(sorted(x + y))


def add(row, key, coefficient):
    row[key] = row.get(key, 0) + coefficient
    if not row[key]:
        del row[key]


def evaluate(terms, start, end, q, peak_cap):
    row = {}
    for coeff, scalar, ops in terms:
        g = start
        word = []
        for name, index in reversed(ops):
            assert g <= peak_cap and not (g > q and index == 0), (terms, g, name, index)
            if name == "w" and index == 0:
                coeff *= g
            else:
                word.append((name, index))
            g -= index
        assert g == end
        add(row, (scalar, tuple(reversed(word))), Fraction(coeff))
    return row


def relation(x, y, i, j, left, right, start, end, allow_top, q, peak_cap):
    """Generate one D(i,j) with an optional extra mode on either side."""
    incoming = start - sum(n for _, n in right)
    outgoing = incoming - i - j
    if i > 0 and j < 0:
        if incoming - j > peak_cap:
            return None
    elif (i, j) in {(0, -1), (1, 0), (0, -2), (2, 0)}:
        peak = max(incoming, outgoing)
        if peak > q:
            return None
        if not allow_top and peak == q and i - j == 1 and "w" not in (x, y):
            return None
    else:
        return None

    terms = []
    for coeff, r, s in ((1, i, j), (-1, i - 1, j + 1)):
        terms.append((coeff, "", left + [(x, r), (y, s)] + right))
        terms.append((-coeff, "", left + [(y, s), (x, r)] + right))
    coeff, label = mul(x, y)
    terms.append((-coeff, "", left + [(label, i + j)] + right))
    if i + j == 0:
        scale, scalar = metric(x, y)
        terms.append((-i * (i - 1) // 2 * scale, scalar, left + right))
    return evaluate(terms, start, end, q, peak_cap)


def span_rows(start, end, letters, allow_top, q, peak_cap):
    for group in letters:
        for x, y, *rest in sorted(set(permutations(group))):
            for i, j in product(range(3), range(-2, 1)):
                k = start - end - i - j
                if (not rest and k != 0) or abs(k) > 2:
                    continue
                extra = [(rest[0], k)] if rest else []
                for left, right in ((extra, []), ([], extra)):
                    row = relation(x, y, i, j, left, right, start, end, allow_top, q, peak_cap)
                    if row:
                        yield row


def reduce_row(row, basis):
    row = row.copy()
    while row:
        pivot = max(row)
        if pivot not in basis:
            break
        scale = row[pivot]
        for key, value in basis[pivot].items():
            add(row, key, -scale * value)
    return row


def check_at(q, name, start, end, letters, pairs, lower_only):
    peak_cap = q if lower_only else q + 1
    raw = [(coeff, "", ops) for coeff, ops in pairs]
    target = evaluate(raw, start, end, q, peak_cap)
    for allow_top in (False, True):
        basis = {}
        for row in span_rows(start, end, letters, allow_top, q, peak_cap):
            row = reduce_row(row, basis)
            if row:
                key = max(row)
                scale = row[key]
                basis[key] = {k: v / scale for k, v in row.items()}
        rem = reduce_row(target, basis)
        print(f"q={q:2} {name:<8} top D(0,-1)={allow_top!s:5} rank={len(basis):3} in span={not rem}")
        if allow_top or lower_only:
            assert not rem, rem


def check(name, start, end, letters, pairs, lower_only=False):
    # The calls below use the q=5 indices, translated uniformly to each q.
    for q in (4, 5, 6, 17):
        check_at(q, name, start + q - 5, end + q - 5, letters, pairs, lower_only)


if __name__ == "__main__":
    def commute(z, n):
        defect = [
            (1, [("a", 0), ("b", -1)]),
            (-1, [("b", -1), ("a", 0)]),
            (1, [("b", 0), ("a", -1)]),
            (-1, [("a", -1), ("b", 0)]),
            (-1, [("ab", -1)]),
        ]
        return ([(d, [(z, n)] + ops) for d, ops in defect]
                + [(-d, ops + [(z, n)]) for d, ops in defect])

    check("[c2,E]", 4, 3, ["abc", ("ab", "c"), ("ac", "b"), ("bc", "a")],
          commute("c", 2), lower_only=True)
    check("[L1,E]", 4, 4, ["wab", "ab", ("ab", "w")],
          commute("w", 1), lower_only=True)
    check("products", 4, 4, ["abc", ("ab", "c"), ("ac", "b"), ("bc", "a")], [
        (1, [("c", 2), ("b", -2), ("a", 0)]),
        (1, [("c", 2), ("a", -1), ("b", -1)]),
        (-1, [("c", 2), ("b", -1), ("a", -1)]),
        (1, [("c", 2), ("ab", -2)]),
        (-1, [("a", 0), ("c", 2), ("b", -2)]),
        (-1, [("c", 1), ("a", 1), ("b", -2)]),
        (1, [("a", 1), ("c", 1), ("b", -2)]),
        (-1, [("ac", 2), ("b", -2)]),
    ])
    check("cross", 4, 5, ["wab", "ab", ("ab", "w")], [
        (1, [("w", 1), ("b", -2), ("a", 0)]),
        (1, [("w", 1), ("a", -1), ("b", -1)]),
        (-1, [("w", 1), ("b", -1), ("a", -1)]),
        (1, [("w", 1), ("ab", -2)]),
        (-1, [("a", 0), ("w", 1), ("b", -2)]),
        (-1, [("a", 1), ("b", -2)]),
    ])
    check("two T", 5, 5, ["wwa", "wa"], [
        (1, [("w", 1), ("w", -1), ("a", 0)]),
        (1, [("w", 1), ("a", -1)]),
        (-1, [("a", 0), ("w", 1), ("w", -1)]),
        (-1, [("a", 1), ("w", -1)]),
    ])
