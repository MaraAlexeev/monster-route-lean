# SPDX-License-Identifier: Apache-2.0
"""Check the saved Gram matrix by exact elimination. Use --rebuild to check every graph.

The full check needs the CTblLib input described in README.md in the current
directory. It may take tens of minutes. No external program is run.
"""
import argparse
import json
from pathlib import Path
from independent_hexagon import Q, n, b, norm_sq, projection, trace


def value(word):
    """Diagonal value on one centered axis. Every binary fork gives b."""
    result = Q(1)
    for component in word.split():
        leaves = component.count("x")
        forks = component.count("(")
        if component.startswith("R"):
            result *= trace(leaves - forks) * b**forks
        else:
            result *= n * b**(leaves - 2)
    return result


def rebuild(words, G):
    from next_moments import average, diagrams, calibrate, parse
    from ninth_relations import KEEP, WORDS, relations, rref
    from molien import mean, sym
    from calibrate18 import calibrate18
    assert words == [WORDS[i] for i in KEEP]
    assert len(WORDS) == 32 and set(WORDS) == set(diagrams(9))
    assert all(value(w) == parse(w)[2] for w in WORDS)
    assert mean(sym[1]) == 0 and mean(sym[9]) == 27
    assert len(relations()) == 8  # also calibrates size 14
    for k in range(2, 8):
        small = list(diagrams(k))
        gram = [[average(w, z) for w in small] for z in small]
        assert len(rref(gram)) == mean(sym[k])
    calibrate(16)
    calibrate18()
    for j, word in enumerate(words):
        for i in range(j+1):
            assert average(words[i], word) == G[j][i], (i, j)
        print("Verified Gram row", j+1, "of", len(words), flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true",
                        help="recalculate the Gram matrix and all dimension checks")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_name("ninth_gram.json").read_text())
    words = data["basis"]
    assert len(set(words)) == len(words) == 24 and all(w.count("x") == 9 for w in words)
    rows = [[Q(x) for x in row] for row in data["lower_triangle"]]
    assert list(map(len, rows)) == list(range(1, 25))
    G = [[rows[max(i, j)][min(i, j)] for j in range(24)] for i in range(24)]
    v = [value(w) for w in words]
    # projection checks every pivot is strictly positive.
    coefficients, residual = projection(G, v, norm_sq(9))
    assert [str(x) for x in coefficients] == data["projection"]
    assert all(sum(x*y for x, y in zip(row, coefficients)) == z for row, z in zip(G, v))
    assert norm_sq(9) - sum(x*y for x, y in zip(coefficients, v)) == residual
    assert str(residual) == data["residual"] and residual > 0
    print("Positive Gram pivots:", len(words))
    print("Squared residual:", residual)
    print("Fraction of squared norm:", residual / norm_sq(9))
    if args.rebuild:
        rebuild(words, G)


if __name__ == "__main__":
    main()
