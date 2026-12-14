# Reproduction guide

[Overview](README.md)

The exact checks below require only Python 3 with assertions enabled. Run from the repository root. The optional numerical search suggested the arrays and constants. None of the certificates depends on rerunning that search.

    python3 -B Classical/Tests/BlockTests/array/finite.py
    python3 -B Classical/Tests/BlockTests/array/dimension.py
    python3 -B Classical/Tests/BlockTests/array/shared.py
    python3 -B Classical/Tests/BlockTests/array/shared.py --second
    python3 -B Classical/Tests/BlockTests/array/verify.py --first
    python3 -B Classical/Tests/BlockTests/path/candidates.py
    python3 -B Classical/Tests/BlockTests/path/double.py
    python3 -B Classical/Tests/BlockTests/path/projection.py
    python3 -B Classical/Tests/BlockTests/path/all_channels.py
    python3 -B Classical/Tests/BlockTests/path/paths.py
    python3 -B Classical/Tests/BlockTests/review/plane.py
    python3 -B Classical/Tests/BlockTests/peak/check.py

The [finite differences](array/finite.txt) and [ranks](array/dimension.txt) are exact. The [first example](array/shared.txt) and [second example](array/shared2.txt) logs include the 154 averaged equations, comparison constants, strengthened endpoint tests and the joint completion. The [rejected replacement tests](path/candidates.txt) exercise the signed obstruction. The [pair](review/plane.txt) and [interval](peak/check.txt) logs cover the two curvature calculations.

The positive controls are the Ising equality data and the six-energy saddle. The saddle passes the stationary tests. Its nonzero cubic on the flat directions contradicts the maximum condition. See the earlier [saddle calculation](../Cubic/Global.md).

These checks cover the finite calculations. The mathematical implications depend on the arguments in the notes, including the prior trace and rigidity arguments. No new Lean verification, independent human approval or publication is claimed.
