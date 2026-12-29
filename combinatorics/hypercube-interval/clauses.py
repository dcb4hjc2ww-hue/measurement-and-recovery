"""Cross-check the recursive Lean order against interval.py, then audit
every target and blocker invariant with simultaneous bit-parallel rounds.
Python 3.10+. No calls to the C++ certificate replay.
"""
from interval import gray, slot, start

def check(d):
    verts, colors = [0], [0]
    for _ in range(d-2):
        verts = [2*x+(s^(i%2)) for i,x in enumerate(verts) for s in (0,1)]
        colors = [s for i,c in enumerate(colors) for s in (c,i%2)]
    n = len(verts)
    assert sorted(verts) == list(range(n))
    assert verts == list(map(gray, range(n)))
    assert colors[1:] == list(map(slot, range(1,n)))
    inv = {v:i for i,v in enumerate(verts)}
    adj = [{inv[v^(1<<a)] for a in range(d-2)} for v in verts]
    for i in range(n):
        if i: assert i-1 in adj[i]
        for j in adj[i]:
            if j>i+1:
                assert colors[j] != colors[i+1] and j-1 in adj[i+1]
    full = (1<<(4*n))-1
    swaps = [(s,full//((1<<s)+1)) for s in [1<<a for a in range(d)]]
    def perm(z,s,b):
        return ((z&b)<<s)|((z>>s)&b)
    def advance(blue):
        white = full^blue
        once = many = 0
        for s,b in swaps:
            mask = perm(white,s,b)
            many |= once&mask
            once |= mask
        unique = blue&once&~many
        extra = 0
        for s,b in swaps: extra |= perm(unique,s,b)
        return blue|extra
    total = 0
    for k in range(n):
        A = lambda i,s: 1<<(4*verts[i]+s)
        B = lambda i,s: A(i,s)<<2
        blue = sum(A(i,0)+A(i,1) for i in range(n))
        for i in range(1,k+1):
            blue ^= A(i,colors[i])|B(i-1,colors[i])
        assert blue==start(d,k+1) and blue.bit_count()==2*n
        required = [0]*(k+1)
        for i in range(1,k+1):
            required[i-1] |= A(i,colors[i])
            required[i-1] |= B(i-1,1-colors[i])
            for v in adj[i]:
                if v>k or v<i-1:
                    required[i-1] |= B(v,colors[i])
        required[k] = B(k,0)|B(k,1)
        for t in range(k-1,-1,-1): required[t] |= required[t+1]
        for t in range(k+1):
            assert not (blue & required[t])
            if t: assert blue & A(t,colors[t])
            total += 1
            blue = advance(blue)
        assert blue==full
    print(f'Q{d}: {n} starts, {total} previous-round checks passed')
    return n,total

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    data = [check(d) for d in range(2,12)]
    print('Total starts and rounds:',*(sum(x) for x in zip(*data)))

