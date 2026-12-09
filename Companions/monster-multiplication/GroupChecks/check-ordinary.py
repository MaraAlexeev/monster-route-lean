"""Make one Lean compilation unit for independent one-worker checking.

Run from GroupChecks. The only argument is a private output directory.
The Lean command, import provenance and transcript are in Ordinary.md.
"""
from pathlib import Path
import sys

dest = Path(sys.argv[1])
parts = ['Bar', 'Positive', 'Charge', 'Dictionary']
files = [Path(f'Ordinary{part}.lean') for part in parts]
imports = []
for p in files:
    for line in p.read_text().splitlines():
        if line.startswith('import ') and not line.startswith('import Ordinary') and line not in imports:
            imports.append(line)
with (dest / 'OrdinaryCompact.lean').open('w') as out:
    print(*imports, sep='\n', file=out)
    print('run_cmd IO.FS.writeFile "loaded" "ready"', file=out)
    for p in files:
        print(f'\n/- From {p} -/', file=out)
        for line in p.read_text().splitlines():
            if not line.startswith('import '):
                print(line, file=out)
        print('\nend', file=out)
