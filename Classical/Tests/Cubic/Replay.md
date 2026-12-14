# Reproducing the checks

The source archive preserves the relative directory structure. From the repository root use Python 3 with assertions enabled. The new exact calculations use the standard library. The numerical searches used to find coefficients are unnecessary for replay.

~~~sh
python3 -B Classical/Notes/check_ising.py
python3 -B Classical/Tests/Traces/seventhTable.py
python3 -B Classical/Tests/Cubic/peak/check.py
python3 -B Classical/Tests/Cubic/global/identities.py
python3 -B Classical/Tests/Cubic/global/plane_exact.py
python3 -B Classical/Tests/Cubic/global/near.py
python3 -B Classical/Tests/Cubic/peak/corr.py
python3 -B Classical/Tests/Cubic/words/probe.py
~~~

The correlation check runs the control in its global form. The mixed-identity check includes a longer optional eighth-degree calculation. For the earlier three-input check use the independent expansion in Classical/Tests/ThreeInputs/check_three.py with SymPy, or the standard-library arithmetic in check_cancellation.py.

The character calculation and the six-index rank check use external data. For [GAP CTblLib 1.3.11](https://files.gap-system.org/pkg/ctbllib-1.3.11.tar.gz) place the supplied data file ctomonst.tbl in Classical/AxisMoments. Its SHA-256 is verified by molien.py. This file is excluded from the archive.

~~~sh
cd Classical/AxisMoments
python3 -B ../Tests/Cubic/words/reference.py
python3 -B ../Tests/Traces/lastslot.py
~~~

The checks verify scalar coefficients, ranks, tensor contractions and inequalities. They cannot certify all deductions in the text. The published project contains earlier work used here.
