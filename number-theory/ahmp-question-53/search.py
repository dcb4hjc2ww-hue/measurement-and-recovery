"""Exhaust Question 5.3 through LIMIT using only integer arithmetic. Python 3.9+."""
from math import isqrt
from bisect import bisect_right

LIMIT = 70_385_835_920_384


def primes_upto(n):
    flags = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((n - p*p)//p + 1)
    return [i for i in range(3, n + 1, 2) if flags[i]]


def represented(factors, target):
    """An exact subset-sum test, with a cheap sufficient test first."""
    divs = [1]
    for p, power, _ in factors:
        first = len(divs)
        while power > 1:
            divs.extend(d * power for d in divs[:first] if d * power <= target)
            power //= p
    divs.sort()
    rem = target
    for d in reversed(divs):
        if d <= rem:
            rem -= d
            if not rem:
                return True
    # Large integers cannot be used as bit positions at this scale.
    # Use explicit include/exclude search on the largest divisors. The
    # tail is discarded only if even all remaining values sum too low.
    def solve(i, rem):
        while i and divs[i-1] > rem:
            i -= 1
        if rem == 0:
            return True
        if prefix[i] < rem:
            return False
        if rem < 200_000 and i > 36:
            mask = (1 << (rem + 1)) - 1
            sums = 1
            for j in range(i):
                sums |= (sums << divs[j]) & mask
                if sums >> rem:
                    return True
            return False
        return solve(i-1, rem-divs[i-1]) or solve(i-1, rem)
    prefix = [0]
    for d in divs:
        prefix.append(prefix[-1] + d)
    return solve(len(divs), target)


def search(bound, candidates=None):
    primes = primes_upto(isqrt(bound))
    found = []
    # counts for deficient prefixes visited, abundant completions with a
    # repeated largest prime, and those that pass every prime deletion.
    counts = {}

    def visit(m, sigma, start, factors):
        row[0] += 1
        budget = bound // m
        deficit = 2*m - sigma
        for i in range(start, len(primes)):
            p = primes[i]
            if p*p > budget:
                break
            t, power = 2, p*p
            while power*p <= budget:
                t, power = t+1, power*p
            # At most t-1 distinct new primes since the largest repeats.
            if deficit*p >= 2*m*(t-1):
                break
            power = series = 1
            while power*p <= budget:
                power *= p
                series = series*p + 1
                n, total = m*power, sigma*series
                if total >= 2*n:
                    if total > 2*n and power > p:
                        row[1] += 1
                        fs = factors + [(p, power, series)]
                        if all(total - total//s * v < 2*(n//r) for r, v, s in fs):
                            row[2] += 1
                            if candidates is not None:
                                candidates.append(n)
                            if not represented(fs, total - 2*n):
                                found.append(n)
                    break
                if n*(p+2)**2 <= bound:
                    visit(n, total, i+1, factors + [(p, power, series)])

    k, h = 0, 1
    while h*(2*h+1)**2 <= bound:
        row = counts[k] = [0, 0, 0]
        visit(h, 2*h-1, bisect_right(primes, 2*h-1),
              [(2, h, 2*h-1)] if k else [])
        k, h = k+1, 2*h
    return sorted(found), counts


if __name__ == "__main__":
    answers, counts = search(LIMIT)
    print("k  prefixes  abundant  primitive_abundant")
    for k, row in counts.items():
        print(k, *row)
    print("Total", *map(sum, zip(*counts.values())))
    print("All qualifying n through", LIMIT, "=", answers)
