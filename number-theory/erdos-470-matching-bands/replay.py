"""Exact tests for the adaptive prime intervals. Standard Python 3.9+ only."""
from math import isqrt
from fractions import Fraction as Q
import json

def primes(lo,hi):
    b=bytearray(b'\1')*(hi-lo+1)
    for d in range(2,isqrt(hi)+1):
        first=max(d*d,((lo+d-1)//d)*d)
        if first<=hi:
            b[first-lo::d]=bytes(1+(hi-first)//d)
    return [lo+i for i,bit in enumerate(b) if bit and lo+i>1]

def isprime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def score(x,p):
    return Q((2*x-p)**2,2*(p-x))

def test(m):
    x=2**m-1
    n=isqrt(x)
    # For z<=a=n+1/2 the right offset is bounded by V(a).
    a2=2*n+1
    root=isqrt(a2*(a2+4*x))
    radius=(root+a2)//2+1
    lo,hi=max(x+2,2*x-radius),min(3*x-1,2*x+radius)
    left,right={},{}
    for p in primes(lo,hi):
        if p==2*x: continue
        j=(p-2*x)**2
        d=2*(p-x)
        t,residue=divmod(j,d)
        if t>n or not 0<2*residue<d: continue
        if p<2*x: left.setdefault(t,p) # largest F
        else: right.setdefault(t,p)    # smallest G
    hits=[]; newly=[]
    for t in sorted(left.keys() & right.keys()):
        p,q=left[t],right[t]
        f,g=score(x,p),score(x,q)
        if t<g<f<t+Q(1,2):
            h=(4*x-p-q)//2 + t
            excess=x*(p+q+1)-p*q
            assert h>=0 and x+h*q<excess<(h+1)*p
            hits.append((t,p,q))
            if not g<t+Q(1,4)<f: newly.append((t,p,q))
    if m<=14:
        # Independent direct enumeration, without a sieve or inverse offsets.
        ps=[p for p in range(x+2,3*x) if isprime(p)]
        h,b={},set()
        for p in ps:
            if p>=2*x:break
            f=score(x,p)
            t=int(f)
            if t>n or not t<f<t+Q(1,2): continue
            for q in ps:
                if q<=2*x:continue
                g=score(x,q)
                if g>=f:break
                if g<=t:continue
                h.setdefault(t,(t,p,q))
                if g<t+Q(1,4)<f:b.add(t)
        assert sorted(h.values())==hits
        assert [v for t,v in sorted(h.items()) if t not in b]==newly
    return dict(m=m,k=m-1,x=x,N=n,matched=sum(t>0 for t,p,q in hits),
                fixed=sum(t>0 for t,p,q in hits)-sum(t>0 for t,p,q in newly),
                extra=sum(t>0 for t,p,q in newly),
                first=next((h for h in newly if h[0]),None),
                zero=next((h[1:] for h in hits if h[0]==0),None))
if __name__=='__main__':
    rows=[test(m) for m in range(5,26)]
    assert [sum(r[t] for r in rows) for t in ("N","fixed","matched","extra")] == [19750,8468,11818,3350]
    print(json.dumps(rows,indent=2))
