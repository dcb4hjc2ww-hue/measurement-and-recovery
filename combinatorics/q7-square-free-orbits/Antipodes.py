"""Small standalone coverage certificate. Python 3.10+, no imports from the project.
Run from this directory. Give three upstream JSONL parts to audit the raw catalogue.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import csv, json, sys

DIGEST = 'a7e1a4c00ed8f8b104cf9ac37f5b27796e37693d5134d8b2af8f3c69070dcc02'
# Bit i of word j selects the i-th edge in direction j, lower endpoint first.
WORDS = [0xee7ee7ee77877877, 0x77e77e77ee1ee1ee, 0xbbdbbdbbdd2dd2dd,
         0x69e7e79696ffff69, 0xe79669e7ff6996ff, 0x96e7e76969ffff96, 0xe7e718e7e718e7e7]
axes = [1 << i for i in range(7)]
slots = [(x,x+d) for d in axes for x in range(128) if not x & d]
W = [e for j,e in enumerate(slots) if WORDS[j//64] >> (j%64) & 1]

def audit(edges):
    N = [0] * 128
    assert len(edges) == 304
    for x,y in edges:
        d = x ^ y
        assert 0 <= x < 128 and 0 <= y < 128 and d in axes and not N[x] & d
        N[x] |= d
        N[y] |= d
    # If x has a,b present, its diagonally opposite corner must lack a or b.
    for x,m in enumerate(N):
        for a,b in combinations((d for d in axes if m & d),2):
            assert N[x^a^b] & (a|b) != a|b
    return sum(N[x] == N[x^127] for x in range(64))

def reps():
    with open('reference/reps.csv',newline='') as f:
        for r in csv.DictReader(f):
            # Public canonical encoding takes the most significant bit first.
            bits = f"{int(r['edges'],16):0448b}"
            yield [e for e,b in zip(slots,bits) if b=='1']

def scan(paths):
    h = sha256()
    raw = sha256()
    rank = {e:i for i,e in enumerate(slots)}
    for path in paths:
        with open(path,'rb') as f:
            for data in f:
                raw.update(data)
                edges=json.loads(data)['edges']
                # Upstream hashes one byte per possible edge in each graph.
                v=bytearray(448)
                for x,y in edges: v[rank[x,y]]=1
                h.update(v)
                yield edges
    assert h.hexdigest() == DIGEST, h.hexdigest()
    print('Upstream adjacency digest verified.',h.hexdigest())
    print('Concatenated input SHA-256',raw.hexdigest())

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    assert audit(W) == 0
    print('Witness passes all square tests, 304 edges, 0 matching antipodal pairs.')
    for desc,G,n in [('representatives',reps(),180)] + (
            [('catalogue',scan(sys.argv[1:]),19866)] if len(sys.argv)>1 else []):
        counts=Counter(audit(edges) for edges in G)
        assert sum(counts.values())==n and min(counts)>0
        print(n,desc, 'counts by matching antipodal pairs',sorted(counts.items()))
