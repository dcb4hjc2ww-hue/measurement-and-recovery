"""Compare against public representatives. No external scripts or solver.
A row of certificates.csv is a map taking a public graph to our labelled graph.
The source bit formerly at position i goes to pi[i]. Apply XOR after permuting.
"""
import csv
from itertools import permutations,combinations,product
from collections import Counter
from pathlib import Path
def slots(n):
    return [(u,u+2**i) for i in range(n) for u in range(2**n) if u&2**i==0]
E,F=slots(7),slots(6)
erank={e:i for i,e in enumerate(E)}
def packed(G):
    return sum(1<<erank[e] for e in G)
def relabel(pi,u):
    return sum((u>>i & 1)<<j for i,j in enumerate(pi))
def unpack(code):
    v=int(code,16)
    return {e for j,e in enumerate(E) if v>>(447-j)&1}
def squarefree(G):
    nb=[set() for _ in range(128)]
    for v,w in G:
        nb[v].add(w)
        nb[w].add(v)
    return all(len(a&b)<2 for a,b in combinations(nb,2))
def get(d):
    with open(d) as f: return list(csv.DictReader(f))
def recover_mappings(G,d):
    V={u for u,v in G if v-u==1<<d}
    if len(V)!=40:return
    # Four isolated link positions recover the two triples of coordinates.
    poles={u for u in V if all((u^1<<j) not in V for j in range(7) if j!=d)}
    if len(poles)!=4:return
    a=min(poles)
    diff=sorted(a^u for u in poles if (a^u).bit_count()==3)
    if len(diff)!=2 or diff[0]&diff[1]:return
    src=[[i for i in range(7) if 1<<i & t] for t in diff]
    p=list(permutations(src[0]))
    q=list(permutations(src[1]))
    for l,r in product(p,q):
        for b,c in [(l,r),(r,l)]:
            order=b+c+(d,)
            pi=tuple(order.index(i) for i in range(7))
            w=[relabel(pi,u) for u in range(128)]
            for t in centers:
                x=w[a]^t
                if {w[u]^x for u in V} != T: continue
                yield pi,w,x
                yield pi,w,x+64
T={u for u in range(64) if 0xe7e718e7e718e7e7>>u&1}
centers=[19,20,43,44]
link={(u,u+64) for u in T}
family={}
for r in get('graphs.csv'):
    H,K=int(r['H'],16),int(r['K'],16)
    G=link|{e for i,e in enumerate(F) if H>>i&1}|{(u+64,v+64) for i,(u,v) in enumerate(F) if K>>i&1}
    family[packed(G)]=(r['matches'],r['first_poles'],r['last_poles'])
assert len(family)==3072
def main():
    found={}
    howmany=Counter()
    reps=get('reference/reps.csv')
    assert len(reps)==180
    for r in reps:
        i=int(r['index'])
        G=unpack(r['edges'])
        assert len(G)==304 and squarefree(G)
        images=Counter()
        nc=0
        for d in range(7):
            num=0
            for pi,w,x in recover_mappings(G,d):
                num+=1
                f=[v^x for v in w]
                g=packed((min(f[u],f[v]),max(f[u],f[v])) for u,v in G)
                assert g in family, (i,d,pi,x)
                images[g]+=1
                if g in found:assert found[g][0]==i
                else:found[g]=i,''.join(map(str,pi)),x
            assert num==0 or num==576
            if num:nc+=1
        if images:
            assert len(set(images.values()))==1
            stab=next(iter(images.values()))
            size=645120//stab
            assert size==int(r['reported_orbit_size'])
            assert size*nc==1120*len(images)
            howmany[nc]+=size
            print('id',i,'placements',nc,'in family',len(images),'stabilizer',stab,'full orbit',size)
    print('Graphs matched',len(found),'of',len(family),'public orbit IDs',len({f[0] for f in found.values()}))
    print('Unique public labelled graphs by number of valid axes',dict(howmany))
    print('Unmatched by pattern',Counter(family[g][0] for g in family.keys()-found.keys()))
    lines=['matches,first_poles,last_poles,public_row,pi,xor']
    for g in sorted(found,key=family.__getitem__):
        lines.append(','.join(map(str,family[g]+found[g])))
    p=Path('certificates.csv')
    data='\n'.join(lines)+'\n'
    if p.exists():assert p.read_text()==data
    else:p.write_text(data)
if __name__=='__main__':
    main()
