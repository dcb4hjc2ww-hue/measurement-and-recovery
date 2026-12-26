"""Check the witness directly. With a C++ transcript, cross-check both censuses."""
from collections import Counter
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def trial(n):
    fs = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            fs[p] += 1
            n //= p
        p += 1
    if n > 1:
        fs[n] += 1
    return fs


def verify_witness():
    n = 70_385_835_920_384
    fs = trial(n)
    require(dict(fs) == {2: 10, 4091: 1, 4099: 2}, "factorization")
    ds = [1]
    for p, a in fs.items():
        ds = [d*p**i for i in range(a+1) for d in ds]
    ds.sort()
    require(len(ds) == len(set(ds)) == 66 and ds[-1] == n, "divisors")
    excess = sum(ds) - 2*n
    require(excess == 47_156, "abundance")
    for m in ds[:-1]:
        require(sum(d for d in ds if m % d == 0) < 2*m, "proper divisor")
    deficits = [2*(n//p)-sum(d for d in ds if (n//p) % d == 0)
                for p in (2, 4091, 4099)]
    require(deficits == [34_384_849_868, 8_409_101, 2032], "deletion deficits")
    reachable = 1
    for d in ds[:-1]:
        if d <= 49_092:
            reachable |= reachable << d
    below = (reachable & ((1 << (excess+1)) - 1)).bit_length() - 1
    above_bits = reachable >> excess
    above = excess + (above_bits & -above_bits).bit_length() - 1
    require((below, above) == (47_136, 49_092), "nearest reachable sums")
    print(f"PASS  n={n}  sigma={sum(ds)}  deficient proper divisors={len(ds)-1}")
    print(f"PASS  {below} < excess {excess} < {above}  (adjacent reachable sums)")
    second = 4_612_600_506_022_608_896
    require(dict(trial(second)) == {2: 14, 65519: 1, 65551: 2}, "second pair")
    s2 = (2**15-1)*(65519+1)*(65551**2+65551+1)
    require(2**15-1+239*65551 < s2-2*second < 240*65519, "second gap")
    print(f"PASS  second example={second}  excess={s2-2*second}")
    return n


def brute(bound):
    # Full small sieve, independent of all prefix pruning.
    sigma = [0]*(bound+1)
    largest = [0]*(bound+1)
    for d in range(1, bound+1):
        for m in range(d, bound+1, d):
            sigma[m] += d
        if d >= 2 and not largest[d]:
            for m in range(d, bound+1, d):
                largest[m] = d
    blocked = bytearray(bound+1)
    for d in range(1, bound+1):
        if sigma[d] >= 2*d:
            for m in range(2*d, bound+1, d):
                blocked[m] = 1
    return [m for m in range(2, bound+1)
            if not blocked[m] and sigma[m] > 2*m and m % (largest[m]**2) == 0]


def compare(path, expected):
    from search import search, LIMIT

    small = []
    search(100_000, small)
    require(sorted(small) == brute(100_000), "small brute-force control")
    print(f"PASS  small control through 100000  candidates={len(small)}")
    candidates = []
    hits, _ = search(LIMIT, candidates)
    require(LIMIT == expected and hits == [expected], "Python result")
    require(len(candidates) == len(set(candidates)) == 25_600, "Python candidates")
    remaining = set(candidates)
    misses = []
    with open(path, encoding="ascii") as lines:
        for line in lines:
            m, *ds = map(int, line.split())
            require(m in remaining, "unexpected or duplicate candidate")
            remaining.remove(m)
            if not ds:
                misses.append(m)
                continue
            require(sum(ds) == m and len(set(ds)) == len(ds), "sum or duplication")
            require(all(0 < d < m and m % d == 0 for d in ds), "invalid divisor")
    require(not remaining and misses == hits, "missing candidates or differing results")
    print("PASS  Python and C++ agree on all 25600 candidate integers")
    print("PASS  25599 explicit sums of distinct proper divisors checked")
    print(f"PASS  only survivor through {LIMIT} inclusive is {hits[0]}")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 verify.py [census-output]")
    answer = verify_witness()
    if len(sys.argv) == 2:
        compare(sys.argv[1], answer)
