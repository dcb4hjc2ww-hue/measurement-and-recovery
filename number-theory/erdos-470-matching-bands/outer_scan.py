"""Exact inward-rounded tests of reflected outer rectangles, Python 3.10+."""
from bisect import bisect_left, bisect_right
from math import isqrt
from pathlib import Path
import json
from check import primes

S = 1 << 32

def up(n, d):
    return (n+d-1)//d

def rectangles(x, t, depth=6):
    # A0 <= S*A < A0+1, similarly for B0. Use an upper K and a lower D.
    a = isqrt(t*(t+2*x)*S*S)-t*S
    b = isqrt((2*t+1)*(2*t+1+4*x)*(S//2)**2)-(2*t+1)*(S//2)
    d = b-a-1
    K = 3*S+up(2*S*(d+2),a)+up(2*S*S*(2*t+1),b)
    z = 0
    for j in range(1,depth+1):
        w = (d+z)*S//K
        if w <= z:
            break
        # The same stricter recurrence defines both sides. Bounds are open.
        u0,u1 = (b+1+z)//S+1,(b+w-1)//S
        v0,v1 = (a+1-w)//S+1+2*t,(a-z-1)//S+2*t
        if u0 <= u1 and v0 <= v1:
            assert 0<u0<=u1<x-1 and 0<v0<=v1<=u0+2*t
            assert 4*t*x < (u0+v0-2*t)*v0
            assert u1*(u1+v1+2*t+2) < 2*(2*t+1)*x
            yield j, 2*x-u1,2*x-u0,2*x+v0,2*x+v1
        z = w

def verify(x,t,p,q):
    h,rem = divmod(4*x-p-q,2)
    h += t
    E = x*(p+q+1)-p*q
    assert rem==0 and h>=0 and x+h*q<E<(h+1)*p
    assert (2*x-p)**2>(2*t+1)*(p-x) and (2*x-q)**2<2*t*(q-x)

def boundary_hits(x,t,ps):
    # Both boundary numbers 2x-B and 2x+C are nonprime by parity.
    B = (isqrt((2*t+1)*(2*t+1+4*x))-(2*t+1))//2
    C = isqrt(t*(t+2*x))+t
    i,j = bisect_left(ps,2*x-B),bisect_right(ps,2*x+C)
    for p in ps[max(i-1,0):i+1]:
        for q in ps[max(j-1,0):j+1]:
            if not x+1<p<2*x<q: continue
            u,v=2*x-p,q-2*x
            if (v<=u+2*t and 4*t*x<(u+v-2*t)*v
                    and u*(u+v+2*t+2)<2*(2*t+1)*x):
                E=x*(p+q+1)-p*q
                assert E>x and (E-x-1)//q==E//p and E%p
                yield p,q

def row(m,old):
    x = 2**m-1
    n = isqrt(x)
    rad = isqrt(9*x*n)+1
    ps = list(primes(max(x+2,2*x-rad),2*x+rad+1))
    ls,rs = {},{}
    for p in ps:
        a,b = (p-2*x)**2,2*(p-x)
        t,r = divmod(a,b)
        if 1<=t<=n and 0<2*r<b:
            (ls if p<2*x else rs).setdefault(t,(r,b))
    core = {t for t,(l,h) in ls.items() if t in rs and l*rs[t][1]>h*rs[t][0]}
    assert len(core)==old['matched'] and old['m']==m
    out,new,first,by = set(),set(),None,[0]*6
    pairs = 0
    near=set()
    for t in range(1,min(n,x//16)+1):
        if list(boundary_hits(x,t,ps)): near.add(t)
        for j,l,r,b,e in rectangles(x,t):
            assert l>=2*x-rad and e<=2*x+rad
            i,a,c,d=bisect_left(ps,l),bisect_right(ps,r),bisect_left(ps,b),bisect_right(ps,e)
            if i==a or c==d: continue
            by[j-1]+=1
            out.add(t)
            if t not in core:
                new.add(t)
                if first is None: first = [t,j,ps[i],ps[c]]
            for p in ps[i:a]:
                for q in ps[c:d]:
                    verify(x,t,p,q)
                    pairs += 1
    return dict(m=m,labels=n,outer_eligible=min(n,x//16),ordered=len(core),
                outer=len(out),added=len(new),union=len(core|out),
                pairs=pairs,nearest=len(near),extra=len(near-core-out),combined=len(core|out|near),
                by_strip=by,first_added=first)

if __name__=='__main__':
    old = json.loads(Path(__file__).with_name('adaptive-counts.json').read_text())
    rows = [row(r['m'],r) for r in old]
    totals = {k:sum(r[k] for r in rows) for k in
              ('labels','outer_eligible','ordered','outer','added','union','pairs','nearest','extra','combined')}
    print(json.dumps(dict(totals=totals,rows=rows),indent=2))
