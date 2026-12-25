"""Test the two adaptive bounds on exactly the earlier 97 windows. Python 3.10+."""
from itertools import accumulate
from math import isqrt
import json
from pathlib import Path
from check import primes

D = 1 << 32


def length_weight(x, t):
    # Round the positive square root down and the subtracted root up.
    a = 2*t+1
    lo = isqrt(a*(a+4*x)*(D//2)**2)
    hi = 1+isqrt(t*(t+2*x)*D**2-1)
    return lo-hi-D//2


def square_weight(x, t):
    return D*x//(8*(2*t+1)) - 9*(D//32)


def evaluate(old):
    k, N = old["k"], old["N"]
    x = 2**(k+1)-1
    assert 1 <= N and 16*N <= x
    radius = 1+isqrt(9*x*N-1)
    a, b = 2*x-radius, 2*x+radius
    prev, gaps = a, []
    left, right = {}, {}
    for p in primes(a+1, b):
        gaps.append(p-prev)
        prev = p
        if p <= x+1 or p == 2*x:
            continue
        num, den = (p-2*x)**2, 2*(p-x)
        t, r = divmod(num, den)
        if 1 <= t <= N and 0 < 2*r < den:
            if p < 2*x:
                left.setdefault(t, (r, den))
            else:
                right.setdefault(t, (r, den))
    gaps.append(b-prev)
    gaps.sort(reverse=True)
    prefix = [0] + list(accumulate(gaps[:2*N]))
    moment = sum(g*g for g in gaps)
    assert sum(gaps) == 2*radius and moment == old["upper_gap_cost"]
    observed = sum(left[t][0]*right[t][1] > right[t][0]*left[t][1]
                   for t in left.keys() & right.keys())
    # If at least j labels miss, even the j smallest true weights must fit.
    # Both true weight functions decrease. We take the rightmost j terms.
    sum_len = sum_sq = lower_len = lower_sq = 0
    for t in range(N, 0, -1):
        j = N+1-t
        sum_len += length_weight(x, t)
        sum_sq += square_weight(x, t)
        if sum_len > D*prefix[min(2*j, len(prefix)-1)]:
            # Any j misses would give a subset of exactly j misses.
            lower_len = max(lower_len,t)
        if sum_sq >= D*moment:
            lower_sq = max(lower_sq,t)
    assert max(lower_len, lower_sq) <= observed
    return dict(k=k, N=N, old_quarter_sufficient=old["sufficient"],
                adaptive_by_length=lower_len, adaptive_by_squares=lower_sq,
                observed_ordered_labels=observed, largest_total=prefix[-1],
                length_floor_scaled=sum_len, squares_floor_scaled=sum_sq)


if __name__ == "__main__":
    source = Path(__file__).with_name("gap-results.json")
    rows = [evaluate(row) for row in json.loads(source.read_text())["rows"]]
    stats = {key: sum(row[key]>0 for row in rows)
             for key in ("old_quarter_sufficient","adaptive_by_length","adaptive_by_squares")}
    print(json.dumps(dict(scale=D, windows=len(rows), sufficient=stats, rows=rows), indent=2))

