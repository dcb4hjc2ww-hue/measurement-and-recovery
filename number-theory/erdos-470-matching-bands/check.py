"""Exact segmented sieve and prime-band tests. Run with Python 3.10+."""
from collections import defaultdict
from math import isqrt
import json


def primes(lo, hi):
    """All primes in [lo,hi), using a short sieve from 2 to sqrt(hi-1)."""
    assert 2 <= lo < hi
    top = isqrt(hi - 1)
    small = bytearray(b'\1') * (top + 1)
    block = bytearray(b'\1') * (hi - lo)
    for p in range(2, top + 1):
        if small[p]:
            if p*p <= top:
                small[p*p::p] = bytes((top - p*p)//p + 1)
            start = max(p*p, (lo+p-1)//p*p)
            if start < hi:
                block[start-lo::p] = bytes((hi-1-start)//p+1)
    return (lo+i for i, bit in enumerate(block) if bit)


def scores(k):
    x = 2**(k+1)-1
    T = isqrt(x-1)+1
    L, R = defaultdict(list), defaultdict(list)
    for sign, table in ((-1,L),(1,R)):
        def bound(t):
            return isqrt(t*t+2*t*x)+sign*t
        a, b = bound(T), bound(2*T)+1
        lo, hi = sorted((2*x+sign*a,2*x+sign*b))
        for prime in primes(lo,hi+1):
            w = sign*(prime-2*x)
            d = x+sign*w
            if w <= 0 or d <= 1:
                continue
            t,s = divmod(w*w,2*d)
            if T <= t < 2*T and (d < 2*s < 2*d if sign<0 else 0 < 2*s < d):
                table[t].append(prime)
    # Independent enumeration without inverse endpoints or a segmented sieve.
    if k <= 11:
        for sign, table in ((-1,L),(1,R)):
            for t in range(T,2*T):
                brute = set()
                for w in range(1, 2*x+1):
                    d = x+sign*w
                    if d <= 1:
                        continue
                    a = 4*t + int(sign<0)
                    if a*d < 2*w*w < (a+1)*d:
                        n = 2*x+sign*w
                        if all(n%p for p in range(2,isqrt(n)+1)):
                            brute.add(n)
                assert brute == set(table.get(t, ()))
    both = sorted(L.keys() & R.keys())
    assert len(both) >= len(L)+len(R)-T
    pairs = 0
    example = None
    for t in both:
        for p in L[t]:
            for q in R[t]:
                u,v = 2*x-p, q-2*x
                h = (u-v)//2+t
                assert x+1 < p < q and h >= 0 and (u-v)%2 == 0
                assert (4*t+1)*(x-u) < 2*u*u < (4*t+2)*(x-u)
                assert 4*t*(x+v) < 2*v*v < (4*t+1)*(x+v)
                # Reconstruct the divisor excess directly from n's factors.
                n = (1<<k)*p*q
                E = x*(p+1)*(q+1)-2*n
                assert x+h*q < E < (h+1)*p
                if k <= 11:
                    for i in range(E//p+1):
                        assert (E-i*p)%q > x
                if example is None:
                    example = dict(t=t,p=p,q=q,n=str(n),u=u,v=v,h=h)
                pairs += 1
    data = dict(k=k,x=x,T=T,left_labels=len(L),right_labels=len(R),
                common_labels=len(both),pigeonhole_min=max(0,len(L)+len(R)-T),
                prime_pairs=pairs,example=example)
    if not both and L and R:
        data.update(left=dict(L), right=dict(R))
    return data


if __name__ == '__main__':
    rows = [scores(k) for k in range(5,26)]
    print(json.dumps(dict(band='ceil(sqrt(x)) <= t < 2 ceil(sqrt(x))',
                          total_pairs=sum(r['prime_pairs'] for r in rows),
                          rows=rows), indent=2))

