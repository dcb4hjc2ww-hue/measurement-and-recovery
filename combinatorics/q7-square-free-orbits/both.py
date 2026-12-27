"""Construct all graphs in the theorem. Check them independently of four.py.
Use python3 both.py with assertions enabled. Each hexadecimal mask gives a
coordinate-ordered six-cube, low bit first as in four.py.
"""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
X,Y = [0,1,5,7,6,2],[0,1,3,7,6,4]
A,B = [4,3],[2,5]
def at(x,y):
    return x+8*y
def edge(a,b):
    return min(a,b),max(a,b)
def facet(h,v,t):
    # t is a 4-bit pole word. A one retains the x group at that center.
    out=set()
    for j,y in enumerate(Y+B):
        a=h[j%2] ^ int(j>=6)
        for i in range(a,6,2):
            out.add(edge(at(X[i],y),at(X[(i+1)%6],y)))
        for i,x in enumerate(X):
            if j<6 or (t >> ((i%2)*2+(j%2)))&1:
                out.add(edge(at(x,y),at(A[i%2],y)))
    for i,x in enumerate(X+A):
        a=v[i%2] ^ int(i>=6)
        for j in range(a,6,2):
            out.add(edge(at(x,Y[j]),at(x,Y[(j+1)%6])))
        for j,y in enumerate(Y):
            if i<6 or not (t >> ((i%2)*2+(j%2)))&1:
                out.add(edge(at(x,y),at(x,B[j%2])))
    return out
T = {at(x,y) for x,y in list(product(X,Y))+list(product(A,B))}
assert sum(1<<i for i in T)==0xe7e718e7e718e7e7
link = {(u,u+64) for u in T}
assert len(link)==40
dims=range(7)
edges=[(u,u^(1<<d)) for d in dims for u in range(128) if not (u>>d)&1]
rank={e:i for i,e in enumerate(edges)}
def mask(G):
    return sum(1<<rank[e] for e in G)
faces=[]
for a,b in combinations(range(7),2):
    for u in range(128):
        x,y=u^(1<<a),u^(1<<b)
        if min(x,y)<u:continue
        z=x^(1<<b)
        faces.append(mask([(u,x),(u,y),(x,z),(y,z)]))
assert len(set(faces))==len(faces)==672
rank6={e:i for i,e in enumerate(e for e in edges if max(e)<64)}
def code6(G):
    return f'{sum(1<<rank6[e] for e in G):048x}'
def graphword(h,v,g,k):
    return ''.join(map(str,h+v))+f',{g:01x},{k:01x}'
def complement(h):
    return tuple(i^1 for i in h)
def check():
    possible=[]
    for a in product((0,1),repeat=6):
        if all(a[j]+a[(j+1)%6]<=1 for j in range(6)) and sum(a)==3:possible.append(a)
    assert len(possible)==2
    hs=set()
    D=Counter()
    order=Counter()
    words=set()
    lines=['matches,first_poles,last_poles,H,K']
    first='18e7e7e7e718e7e7e7e7e718bddbdbbd7ee7e77ee77e7ee7'
    examples=set()
    for t in product((0,1),repeat=4):
        h,v=t[:2],t[2:]
        L=[facet(h,v,n) for n in range(16)]
        R=[facet(complement(h),complement(v),n) for n in range(16)]
        for g,k in product(range(16),repeat=2):
            H,K=L[g],R[k]
            assert len(H)==len(K)==132
            G=H|link|{(u+64,w+64) for u,w in K}
            z=mask(G)
            assert len(G)==z.bit_count()==304
            bad=sum(z&s==s for s in faces)
            if h[0]==h[1] and v[0]==v[1]:
                assert bad==18
                continue
            assert bad==0 and z not in words
            words.add(z)
            dx=(g.bit_count()+k.bit_count())
            profile=[(z>>(i*64)&(2**64-1)).bit_count() for i in dims]
            assert profile==[40+dx]*3+[48-dx]*3+[40]
            D[dx]+=1
            a,b=code6(H),code6(K)
            hs.add(a)
            order[a]+=1
            lines.append(f'{graphword(h,v,g,k)},{a},{b}')
            if a==first:examples.add(b)
    assert len(words)==3072 and len(hs)==192 and set(order.values())=={16}
    assert len(examples)==16
    assert list(sorted(D.values()))==[12,12,96,96,336,336,672,672,840]
    print('All 4096 words tested against 672 faces each. Rejected 1024, each with 18 squares.')
    print('Distinct labeled 304-edge graphs',len(words),'first halves',len(hs),'partners per half',set(order.values()))
    print('Number by x-oriented pole count',sorted(D.items()))
    print('Graphs attaining 48 in three directions',D[0]+D[8])
    print('Graphs with no saturated coordinate triple',len(words)-D[0]-D[8])
    if Path('single.txt').exists():
        other=set(s.split(',')[1] for s in Path('single.txt').read_text().splitlines() if len(s.split(',')[0])==4 and s[0] in '01')
        assert other==examples
        print('Same 16 hidden halves as the independent incidence certificate.')
    path=Path('graphs.csv')
    data='\n'.join(lines)+'\n'
    if path.exists():assert data==path.read_text()
    else:path.write_text(data)
if __name__=='__main__':
    check()
