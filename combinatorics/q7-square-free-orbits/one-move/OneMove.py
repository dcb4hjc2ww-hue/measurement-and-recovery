"""Direct one-move check, independent of the census and all search code. Python 3.11+."""
import csv,itertools,re
from pathlib import Path
here=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError('Run with assertions')
steps=[1<<k for k in range(7)]
slots=[(v,v+d) for d in steps for v in range(128) if not v&d]
def graph(hexcode):
    assert len(hexcode)==112
    return {e for e,b in zip(slots,f'{int(hexcode,16):0448b}',strict=True) if b=='1'}
def test(E):
    assert len(E)==304 and E<=set(slots)
    stars=[set() for _ in range(128)]
    for u,v in E:
        stars[u].add(u^v)
        stars[v].add(u^v)
    # A 4-cycle would give two distinct common neighbors.
    N=[{u^b for b in D} for u,D in enumerate(stars)]
    assert all(len(N[x]&N[y])<=1 for x,y in itertools.combinations(range(128),2))
    return [x for x in range(64) if stars[x]==stars[127-x]]
with (here/'data/reps.csv').open() as f:reps=list(csv.DictReader(f))
inputs=re.findall(r'\(0x([0-9a-f]+),\s*([0-9]+)\)',(here/'Inputs.lean').read_text())
assert len(reps)==len(inputs)==180
for i,(r,(hexcode,w)) in enumerate(zip(reps,inputs,strict=True)):
    assert int(r['index'])==i and hexcode==r['edges'] and int(w) in test(graph(hexcode))
print('Checked all 180 input graphs and the 180 Lean pair witnesses in order.')
old=graph(reps[123]['edges'])
remove={(124,125),(125,127),(117,125)}
insert={(109,125),(93,125),(61,125)}
assert remove<=old and not insert&old
new=(old-remove)|insert
assert test(old)==[10] and test(new)==[]
print('Index 123, center 125. Before: 304 edges, square-free, only pair (10,117).')
print('After: 304 edges, square-free, zero matching pairs.')
print('Changed graph',f"{int(''.join('1' if e in new else '0' for e in slots),2):0112x}")
