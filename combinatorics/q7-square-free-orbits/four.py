"""Independent 64+64 vertex certificate, no previous search or packages needed.
Run python3 four.py without -O. Edge i is the i-th coordinate-ordered edge.
"""
from itertools import combinations, product
from collections import Counter

HEX = '18e7e7e7e718e7e7e7e7e718bddbdbbd7ee7e77ee77e7ee7'
T = int('e7e718e7e718e7e7',16)
def cube(n):
    return [(u,u+2**i) for i in range(n) for u in range(2**n) if u&2**i==0]
def faces(n):
    return [frozenset(((u,u+a),(u,u+b),(u+a,u+a+b),(u+b,u+a+b)))
            for a,b in combinations([2**i for i in range(n)],2)
            for u in range(2**n) if not u&(a+b)]
def profile(G,n):
    return [sum((u^v)==2**d for u,v in G) for d in range(n)]
def pack(G):
    return f'{sum(2**i for i,e in enumerate(cube(6)) if e in G):048x}'

edges = cube(6)
H = {e for i,e in enumerate(edges) if int(HEX,16)>>i&1}
links = {(u,u+64) for u in range(64) if T>>u&1}
A = {e for e in edges if e not in H or any(not (T>>u&1) for u in e)}
assert len(H)==132 and len(links)==40 and len(A)==156
assert not any(s<=H for s in faces(6))
squares = [s for s in faces(6) if s<=A]
def degrees(family):
    return Counter(e for s in family for e in s)
d = degrees(squares)
B = [s for s in squares if sum(d[e]==5 for e in s)<3]
R = [s for s in squares if s not in B]
f = degrees(B)
assert (len(squares),len(B),len(R))==(96,72,24)
assert Counter(f[e] for e in A)=={3:36,2:72,1:36,0:12}
eligible = {e for e in A if f[e]==3}
cuts = [s & eligible for s in B]
assert Counter(map(len,cuts))=={1:36,2:36}
fixed = set().union(*(s for s in cuts if len(s)==1))
assert len(fixed)==12 and all(len(s&fixed)==1 for s in R)
poles = [19,20,43,44]
def edge(v,i):
    return tuple(sorted((v,v^(2**i))))
groups = [[{edge(v,i) for i in r} for r in [range(3),range(3,6)]] for v in poles]
assert eligible == fixed.union(*(g for pair in groups for g in pair))
assert Counter(s for s in cuts if len(s)==2) == Counter(
    frozenset((e,g)) for a,b in groups for e in a for g in b)
assert all(sum(e in s and len(s)==1 for s in cuts)==3 for e in fixed)
print("Internal squares left",len(squares),"counted squares",len(B),"max incidence",max(f.values()))
print("Forced omissions", sorted(fixed))
print("Independent centers",poles)
assert len(faces(7))==672
atlas = {}
for bits in product(range(2),repeat=4):
    omit=fixed.union(*(lr[b] for lr,b in zip(groups,bits)))
    K=A-omit
    G=H|links|{(u+64,v+64) for u,v in K}
    assert len(K)==132 and len(G)==304 and not any(s<=G for s in faces(7))
    assert not any(T>>u&1 and T>>v&1 for u,v in H & K)
    k=sum(bits)
    assert profile(G,7)==[44+k]*3+[44-k]*3+[40]
    atlas[bits]=K
for a,b in combinations(atlas,2):
    assert len(atlas[a]^atlas[b])==6*sum(x!=y for x,y in zip(a,b))
print("16 completions, 672 squares per completion, all 120 distance checks passed")
if __name__=="__main__":
    print("bits,hidden_half,counts_per_direction")
    for bits,K in atlas.items():
        m=sum(bits)
        print(''.join(map(str,bits)),pack(K),' '.join(map(str,[44+m]*3+[44-m]*3+[40])),sep=',')
