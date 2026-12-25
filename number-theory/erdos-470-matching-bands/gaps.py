"""Check a sufficient prime-gap bound from Gap-cost.md using only integers."""
import json
from math import isqrt
from check import primes


def gap_test(k, N):
    x = 2**(k+1)-1
    assert 16*N <= x
    # Round the outer endpoints out. Clipping to the smaller true interval
    # can only decrease the partition's sum of squared lengths.
    w = isqrt(9*x*N-1)+1
    prev = 2*x-w
    cost = 0
    for prime in primes(prev+1, 2*x+w):
        cost += (prime-prev)**2
        prev = prime
    cost += (2*x+w-prev)**2
    # Round each x/t down, so we only report a strict sufficient inequality.
    floor_sum = sum(x//t for t in range(1,N+1))
    return dict(k=k,N=N,upper_gap_cost=cost,lower_harmonic_times_x=floor_sum,
                sufficient=256*cost < floor_sum)



def direct_check(k):
    """Compute label 1 directly without using prime-gap costs."""
    x = 2**(k+1)-1
    out = []
    for sign in (-1,1):
        c = 4+int(sign<0)
        def offset(i):
            return (isqrt(i*i+8*x*i)+sign*i)//4
        lo,hi = sorted(2*x+sign*offset(i) for i in (c,c+1))
        hits = [p for p in primes(lo-1,hi+2)
                if c*(p-x) < 2*(p-2*x)**2 < (c+1)*(p-x)]
        out.append(hits)
    for p in out[0]:
        for q in out[1]:
            h = ((2*x-p)-(q-2*x))//2 + 1
            E = x*(p+1)*(q+1)-(1<<(k+1))*p*q
            assert h >= 0 and x+h*q < E < (h+1)*p
    return dict(k=k, t=1, left_primes=len(out[0]), right_primes=len(out[1]),
                pairs=len(out[0])*len(out[1]), first=[v[0] for v in out])


if __name__ == '__main__':
    rows = [gap_test(k,N) for k in range(7,32)
            for N in sorted({1,8,64,isqrt(2**(k+1)-1)}) if 16*N < 2**(k+1)]
    direct = [direct_check(row["k"]) for row in rows
              if row["N"] == 1 and row["sufficient"]]
    print(json.dumps(dict(rows=rows, direct=direct), indent=2))
