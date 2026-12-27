"""Read the dense-cube orbit lists. Brute count the two sorts of exceptional faces."""
from collections import Counter
from pathlib import Path
from itertools import combinations
from math import comb
assert __debug__
for n, target, size in [(5,56,11),(5,55,546),(5,54,39747),(6,132,122),(6,131,12114)]:
    raw=Path(f"private/q{n}-{target}.bin").read_bytes()
    N=1<<n
    assert len(raw)==size*N
    tests=[(x,x^i^j,i|j) for a,b in combinations(range(n),2)
           for i,j in [(1<<a,1<<b)] for x in range(N) if not x&(i|j)]
    cnt=Counter()
    corners=Counter()
    for k in range(0,len(raw),N):
        g=raw[k:k+N]
        E=O=0
        for x,y,m in tests:
            p,q=g[x]&m,g[y]&m
            if not (p|q):
                E+=1
                if n==5 and target==54:
                    i=m&-m
                    degs=tuple(sorted(g[v].bit_count() for v in (x,y,x^i,y^i)))
            elif p==q:
                assert p!=m
                O+=1
        assert E-O==sum(comb(x.bit_count(),2) for x in g)-(n-1)*target+len(tests)
        cnt[E,O]+=1
        if n==5 and target==54 and E==1 and O==0:
            corners[degs]+=1
    positive=sum(v for (e,o),v in cnt.items() if e>o)
    assert positive==(11 if (n,target)==(5,54) else 0)
    print(f"Q{n} e={target} classes={size} with E>O={positive} and E=1,O=0={cnt[1,0]}")
    print(sorted(cnt.items()))
    if n==5 and target==54:
        assert corners=={(2,2,2,2):6,(2,2,2,3):5}
        print('Single empty, no opposites, corners',sorted(corners.items()))
