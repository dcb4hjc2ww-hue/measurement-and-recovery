"""Read-only verification of the graph crosswalk and moves, no classifier needed.
Use Python 3.10 or later without -O. Write the shortest paths and extra starts to a new directory.
"""
import csv,sys
from collections import Counter, defaultdict, deque
from pathlib import Path
from itertools import combinations
from functools import lru_cache
if not __debug__: raise RuntimeError('Assertions required')
base=Path(__file__).resolve().parent
def read(file):
    with (base/file).open() as f:return list(csv.DictReader(f))
V=range(128)
B=[1<<j for j in range(7)]
edges=[(v,v^b) for b in B for v in V if not v&b]
def decode(h):
    assert len(h)==112
    D=[0]*128
    for (u,v),bit in zip(edges,format(int(h,16),'0448b')):
        if bit=='1':D[u]|=u^v;D[v]|=u^v
    assert sum(m.bit_count() for m in D)==608
    return D
def matches(D):
    return sum(D[x]==D[x^127] for x in range(64))
@lru_cache(None)
def perm(p):
    assert sorted(p)==list('0123456')
    return [sum(1<<int(t) for j,t in enumerate(p) if x&(1<<j)) for x in V]
def certify(D,T,a,p):
    q=perm(p)
    assert a in V and all(q[D[x]]==T[q[x]^a] for x in V)
def verify_file():
    samples=(base/'data/Q7.txt').read_text().splitlines()
    G={i:decode(h) for i,h in enumerate(samples,1)}
    assert len(G)==1422
    refs=read('data/reps.csv')
    seeds={}
    for r in read('data/reference.csv'):
        a,i=int(r['source_row']),int(r['local_row'])
        origin=refs[a-1]
        assert int(origin['index'])==a-1 and i not in seeds
        D=decode(origin['edges'])
        certify(D,G[i],int(r['flip_mask']),r['axis_permutation'])
        assert matches(D)==int(r['matching_pairs'])>0
        seeds[i]=a
    assert len(refs)==len(seeds)==180 and set(seeds.values())==set(range(1,181))
    cert={}
    adj={i:{} for i in G}
    for number,r in enumerate(read('moves.csv'),1):
        i,x,r0,r1,j,t=map(int,[r[k] for k in ('source','vertex','removed','added','target','flip')])
        key=i,x,r0,r1
        assert key not in cert and i!=j and x in V
        assert r0.bit_count()==r1.bit_count()==3 and r0&G[i][x]==r0 and not r1&G[i][x]
        H=G[i].copy()
        H[x]^=r0|r1
        for b in B:
            if (r0|r1)&b:H[x^b]^=b
        certify(H,G[j],t,r['permutation'])
        cert[key]=number
        adj[i].setdefault(j,number)
    # A link between two neighbors of x through a second vertex is
    # exactly the forbidden event. Use 128-bit neighborhood sets.
    bymask=[[b for b in B if b&m] for m in V]
    possible=[[m for m in V if m.bit_count()==d] for d in range(8)]
    for i,D in G.items():
        N=[sum(1<<(x^b) for b in bymask[D[x]]) for x in V]
        for x,old in enumerate(D):
            forbidden=[b|c for b,c in combinations(B,2) if N[x^b]&N[x^c]&~(1<<x)]
            assert not any(z&old==z for z in forbidden)
            for new in possible[old.bit_count()]:
                if new!=old and not any(z&new==z for z in forbidden):
                    cert.pop((i,x,old&~new,new&~old))
    assert not cert
    # Union-find with component minimum as canonical label.
    root={i:i for i in G}
    def find(i):
        while root[i]!=i:
            root[i]=root[root[i]];i=root[i]
        return i
    for i in G:
        for j in adj[i]:
            assert i in adj[j]
            u,v=sorted([find(i),find(j)])
            root[v]=u
    sizes=Counter(map(find,G))
    reached=set(map(find,seeds))
    queue=deque(sorted(seeds))
    dist={i:0 for i in queue}
    parent={i:('','') for i in queue}
    while queue:
        i=queue.popleft()
        for j in sorted(adj[i]):
            if j not in dist:
                dist[j]=dist[i]+1;parent[j]=i,adj[i][j];queue.append(j)
    assert set(dist)=={i for i in G if find(i) in reached}
    for i in dist:
        assert all(dist[j]<=dist[i]+1 for j in adj[i])
    zero={i for i,g in G.items() if not matches(g)}
    new=sorted(set(sizes)-reached)
    # Verify the numerical claims as well as producing the table.
    assert len(read('moves.csv')) == 11847
    assert sum(map(len, adj.values())) == 2 * 4757
    assert Counter(sizes.values()) == {1: 33, 10: 2, 269: 2, 365: 1, 466: 1}
    assert Counter(map(find, seeds)) == {2: 177, 27: 3}
    assert sizes[2] == 466 and sizes[27] == 269
    assert len(dist) == 735 and max(dist.values()) == 8 and len(new) == 37
    assert len(zero) == 445 and len(zero - dist.keys()) == 259
    assert all(not adj[i] for i in (1224, 1228, 1328, 1329, 1330, 1403))
    print('Verified 4757 undirected links. All six additional rows are isolated.')
    print('Reference classes and move certificates verified',len(seeds),len(read('moves.csv')))
    print('Components',len(sizes),'by size',dict(sorted(Counter(sizes.values()).items())))
    print('Components with a reference member (min row, size, reference count)',[(i,sizes[i],sum(find(j)==i for j in seeds)) for i in sorted(reached)])
    print('Classes by minimum moves from the reference',dict(sorted(Counter(dist.values()).items())))
    print('Reachable',len(dist),'unreachable',len(G)-len(dist),'extra starts',len(new))
    print('No matched antipodes by distance',dict(sorted(Counter(dist.get(i,-1) for i in zero).items())),'(-1 means unreachable)')
    print('Additional starts by local row',new)
    if zero&dist.keys():
        w=min(zero&dist.keys(),key=lambda i:(dist[i],i))
        way=[]
        while w not in seeds:
            p,n=parent[w];way.append((p,n,w));w=p
        print('Shortest path to no match, 1-based reference row',seeds[w],'(local row, move number, local row)',way[::-1])
    if len(sys.argv)>1:
        out=Path(sys.argv[1])
        out.mkdir(exist_ok=False)
        with (out/'reachability.csv').open('x',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow('row,component,component_size,reference_row,matched_antipodes,distance,previous_row,move_number,extra_seed'.split(','))
            for i in G:w.writerow([i,find(i),sizes[find(i)],seeds.get(i,''),matches(G[i]),dist.get(i,'NA'),*parent.get(i,('','')),int(i in new)])
if __name__=='__main__':verify_file()
