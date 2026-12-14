"""Recreate the new certificates in a temporary copy. Python 3.9+."""
from pathlib import Path
from subprocess import run
import sys, tempfile, shutil
base=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as root:
    p=Path(root)/'double-top'
    p.mkdir()
    f=Path(root)/'free-points'
    f.mkdir()
    for d,to in [(base,p),(base.parent/'free-points',f)]:
        for file in d.iterdir():
            if file.suffix in {'.py','.csv','.txt'}:
                shutil.copyfile(file,to/file.name)
    tests=['../free-points/verify.py','../free-points/shell.py','genus_weyl.py ../free-points','check_word.py','check_anchor.py --compare',
           'anchor_adams.py','check_global.py','check_local.py','check_rank25.py','check_open.py']
    for cmd in tests:
        print('python3 -B '+cmd,flush=True)
        run([sys.executable,'-B']+cmd.split(),cwd=p,check=True)
    if (p/'word14.csv').read_bytes()!=(base/'word14.csv').read_bytes():
        raise AssertionError('Certificate mismatch')
    print('Verified word14.csv byte for byte in an isolated copy.')
