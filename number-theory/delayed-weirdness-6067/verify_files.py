"""Small offline consistency check. Read the theorem as well as verifying its bytes."""
from pathlib import Path
import hashlib, json, re
if not __debug__:
    raise SystemExit("Run without -O")
D=Path(__file__).resolve().parent
names=set()
for line in (D/'SHA256SUMS').read_text().splitlines():
    h,leaf=line.split('  ',1)
    if Path(leaf).name != leaf or leaf in names:raise ValueError('Unsafe or duplicate path')
    names.add(leaf)
    if hashlib.sha256((D/leaf).read_bytes()).hexdigest()!=h:raise ValueError('Hash mismatch '+leaf)
mods=['PrimePowerLifts','Seventy','WeirdInterval','DelayedArithmetic','DelayedWitness','DelayedFailure']
for name in mods:
    leaf=name+'.lean'
    assert leaf in names
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',(D/leaf).read_text()):
        raise ValueError(leaf)
assert 'lake-manifest.json' in names and 'lean-toolchain' in names
p=json.loads((D/'lake-manifest.json').read_text())
assert next(x for x in p['packages'] if x['name']=='mathlib')['rev']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
print('Checked',len(names),'manifest entries and the six Lean sources.')
