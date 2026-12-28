"""Class graph under exchanges of edges at a single vertex.
Each identification explicitly checks a full cube symmetry. Standard library.
"""
from collections import Counter, defaultdict, deque
import csv,sys
from itertools import combinations, permutations, product
from pathlib import Path
from functools import cache
here=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Assertions required")
V=range(128)
dirs=[1<<i for i in range(7)]
def decode(line):
    # column-major directions, low endpoints increasing
    bits=int(line,16)
    G=[0]*128
    for j,i in enumerate(dirs):
        for x in V:
            low=(x&(i-1)) | ((x>>(j+1))<<j)
            if bits>>(447-64*j-low)&1: G[x]|=i
    assert sum(d.bit_count() for d in G)==608
    return G

def rooted(G):
    assert max(x.bit_count() for x in G)<=5
    # A 21-bit digit holds every count, since 5**8 < 2**21.
    R=[1<<(21*v) for v in V]
    N=[[v^i for i in dirs if i&D] for v,D in enumerate(G)]
    for _ in range(8):
        R=[sum(map(R.__getitem__,nb)) for nb in N]
    return [(z>>(21*v))&2097151 for v,z in enumerate(R)]

@cache
def permute(P):
    L=[0]
    for i in P:L+=[z^i for z in L]
    return L

def identify(G,R,H,T):
    # Map a rare vertex, permute its seven neighbors, then verify every direction.
    def groups(x,h,r):
        d=defaultdict(list)
        for i in dirs:d[r[x^i],bool(h[x]&i)].append(i)
        return d
    C=Counter(R)
    x=min(V,key=lambda z:C[R[z]])
    S=groups(x,G,R)
    for y in V:
        if T[y]!=R[x]:continue
        D=groups(y,H,T)
        if S.keys()!=D.keys() or any(len(S[k])!=len(D[k]) for k in S):continue
        for orders in product(*(permutations(D[k]) for k in S)):
            P=[0]*7
            for key,order in zip(S,orders):
                for i,j in zip(S[key],order):P[i.bit_length()-1]=j
            f=permute(tuple(P))
            b=y^f[x]
            if all(f[G[z]]==H[b^f[z]] for z in V):
                return b,''.join(str(i.bit_length()-1) for i in P)
    raise AssertionError('Could not verify the proposed cube symmetry')

def moves(G):
    # Independent enumeration by toggled subsets, using square completion at the center.
    for x,D in enumerate(G):
        for r in range(1,min(D.bit_count(),7-D.bit_count())+1):
            for rem in combinations([i for i in dirs if i&D],r):
                retained=D^sum(rem)
                for add in combinations([i for i in dirs if not i&D],r):
                    T=retained|sum(add)
                    if any(G[x^i]&j and G[x^j]&i for i in add for j in dirs if j!=i and j&T):continue
                    H=G.copy()
                    H[x]=T
                    for i in rem+add:H[x^i]^=i
                    yield x,sum(rem),sum(add),H

def main():
    lines=(here/'data/Q7.txt').read_text().splitlines()
    graphs={i:decode(s) for i,s in enumerate(lines,1)}
    lookup={}
    for k,G in graphs.items():
        R=rooted(G)
        lookup[tuple(sorted(R))]=(k,R)
    assert len(lookup)==len(graphs)==1422
    nb={k:set() for k in graphs}
    changes=Counter()
    loops=Counter()
    seen=Counter()
    ways=Counter()
    with (here/'moves.csv').open('x') as dest:
        writer=csv.writer(dest)
        writer.writerow(['source','vertex','removed','added','target','flip','permutation'])
        for k,G in graphs.items():
            for x,p,q,H in moves(G):
                changes[p.bit_count()]+=1
                seen[k,x]+=1
                R=rooted(H)
                j,T=lookup[tuple(sorted(R))]
                b,P=identify(H,R,graphs[j],T)
                writer.writerow([k,x,p,q,j,b,P])
                ways[k,j]+=1
                if k==j:loops[k]+=1
                else:nb[k].add(j)
    assert all(v==1 for v in seen.values())
    assert all(k in nb[j] for k in nb for j in nb[k])
    assert all(r>1 for r in changes)
    print('Rows by exchange size',dict(changes),'self-equivalent moves',sum(loops.values()),'on',len(loops),'classes')
    print('Classes with outgoing changes',len({k for k,x in seen}),'reaching different classes',sum(bool(L) for L in nb.values()))
    def bfs(k):
        D={k:0}
        Q=deque([k])
        while Q:
            a=Q.popleft()
            for b in nb[a]:
                if b not in D:D[b]=1+D[a];Q.append(b)
        return D
    un=set(nb)
    comp=[]
    while un:
        U=set(bfs(min(un)))
        un-=U
        comp.append(U)
    print('Components',len(comp),'sizes (size: count)',dict(sorted(Counter(map(len,comp)).items())))
    print('Undirected nonloop links',sum(map(len,nb.values()))//2)
    print('Degrees',dict(sorted(Counter(map(len,nb.values())).items())))
    print('Largest component diameter',max(max(bfs(k).values()) for k in max(comp,key=len)))
    if (here/'data/reference.csv').exists():
        ref={int(r['local_row']) for r in csv.DictReader((here/'data/reference.csv').open())}
        assert len(ref)==180
        hit=[U for U in comp if U&ref]
        out=set.union(*hit)
        print('From 180 reference classes',len(hit),'components and',len(out),'classes reachable,',1422-len(out),'unreachable')
        print('Components with a reference member by size',dict(sorted(Counter(map(len,hit)).items())))
        print('Fewest additional starts to reach all',len(comp)-len(hit))
        print('Maximum distance from reference among reachable classes',max(min(v for j,v in bfs(k).items() if j in ref) for k in out))
if __name__=='__main__':main()
