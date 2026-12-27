"""Bind the public representatives and the explicit witness to Lean.
Run without options to verify the existing file, or with --generate to create it.
"""
from pathlib import Path
from Antipodes import slots, W, audit, WORDS
import csv, re, json, sys
assert __debug__
assert audit(W) == 0
w = set(W)
code = f"{int(''.join(str(int(e in w)) for e in slots),2):0112x}"
masks = [sum(1<<i for e in W if e[0]^e[1]==1<<j for i in e) for j in range(7)]
assert masks == [int(x,16) for x in re.findall('0x[0-9a-f]{32}',Path('Switches.lean').read_text())]
for d,m in enumerate(WORDS):
    assert f'{m:016x}' in Path('Coverage.md').read_text()
def star(c,x):
    return sum(1<<j for j in range(7) if (c>>(447-j*64-x%(1<<j)-((x>>(j+1))<<j)))&1)
def edgeStar(c,x):
    return sum((u^v) for k,(u,v) in enumerate(slots) if (c>>(447-k))&1 and x in (u,v))
assert all(star(int(code,16),x)==edgeStar(int(code,16),x) for x in range(128))
rows = list(csv.DictReader(open('reference/reps.csv')))
assert len(rows)==180
entries=[]
for i,row in enumerate(rows):
    hx=row['edges']
    assert int(row['index'])==i and len(hx)==112
    c=int(hx,16)
    x=next(x for x in range(64) if star(c,x)==star(c,127-x))
    assert edgeStar(c,x)==edgeStar(c,127-x)
    entries.append(f'   (0x{hx}, {x})')
content = '''/- Public input from Minamoto, q7_orbit_witnesses.json (see README).
   Coordinate-major, smaller endpoints first, leading bit first. -/
namespace Coverage
def witness : Nat := 0x''' + code + '''
def sample : List (Nat × Nat) :=
  [\\n'''.replace('\\n','\n') + ',\n'.join(entries) + ']\nend Coverage\n'
data = json.dumps(dict(witness_msb=code,low_bit_first_by_axis=[f'{w:016x}' for w in WORDS],
                      unordered_edges=W),indent=1)+'\n'
for dest,body in [('Inputs.lean',content),('witness.json',data)]:
    if sys.argv[1:]==['--generate']:
        with open(dest,'x') as f:f.write(body)
    assert Path(dest).read_text()==body
print('Matched the paper, executable certificate, Lean masks, 448-bit word, edge list and all 180 input rows.')
