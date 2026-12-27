from collections import Counter
from compare import unpack,get
from itertools import combinations
def read(source):
    for r in get(source):
        S=unpack(r['canonical']); a=[0]*128
        for v,w in S:
            a[v]|=v^w;a[w]|=v^w
        yield a
def statistics(a):
    D=[1<<i for i in range(7)]
    d=[x.bit_count() for x in a]
    counts=Counter(d)
    assert counts=={4:32,5:96}
    yield 'matching pairs',sum(a[i]==a[127-i] for i in range(64))
    yield 'both d4',sum(d[x]==d[127-x]==4 for x in range(64))
    yield 'adjacent d4 edges',sum(d[x]==d[x^i]==4 and a[x]&i>0 for i in D for x in range(128) if not x&i)
    yield 'perfect triples',sum(sum(m&t==t for m in a)==32 for t in range(128) if t.bit_count()==3)
    yield 'empty squares',sum(1 for i,j in combinations(D,2) for x in range(128) if not x&(i|j) and not (a[x]|a[x^i^j])&(i|j))
    yield 'max q5',max(sum((a[x]&~(i|j)).bit_count() for x in range(128) if x&(i|j)==b)//2 for i,j in combinations(D,2) for b in [0,i,j,i|j])
    yield 'max q6',max(sum((a[x]&~i).bit_count() for x in range(128) if x&i==b)//2 for i in D for b in [0,i])
    yield 'least q3',min(sum((m&t).bit_count() for k,m in enumerate(a) if k&~t==b)//2 for t in range(128) if t.bit_count()==3 for b in range(128) if not b&t)
if __name__=='__main__':
    import sys
    B={}
    for source in sys.argv[1:]:
        for a in read(source):
            for k,v in statistics(a):B.setdefault(k,Counter())[v]+=1
    for k,d in B.items():print(k,sorted(d.items()))
