# Search for a smaller example

**Computational conclusion.** The only positive integer through $B=70\,385\,835\,920\,384$ that is primitive weird and divisible by the square of its largest prime factor is $B$ itself. Two programs independently enumerate factorizations and test sums. The unrestricted minimum depends on the coverage argument and the programs below. The [Lean proof](Question53.lean) establishes existence and minimality in the [symmetric construction](CONSTRUCTION.md) without these programs.

## Replay without Lean

Use Python 3.9+ and Clang or GCC with C++17 and `unsigned __int128`. From this directory, the following commands keep the explicit sums in a temporary directory for inspection.

```sh
set -e
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra census.cpp -o "$work/census"
"$work/census" > "$work/certificates.txt"
python3 -B verify.py "$work/certificates.txt"
echo "$work"
```

For a quick check of the two examples, run `python3 -B verify.py` alone. For a count by exponent of two, run `python3 -B search.py`. The [full check](check.sh) with `--search` also runs Lean and deletes its temporary certificate stream on exit.

## Why the enumeration covers every case

1. **All proper divisors must be deficient.** If a proper divisor $d$ has a representation by distinct proper divisors, multiplying the summands by $n/d$ gives such a representation for $n$. A perfect divisor has one. An abundant divisor either has one or is itself weird, which violates primitivity. Thus a primitive weird number passes every test $\sigma(n/r)<2n/r$ for prime $r\mid n$. Conversely these tests imply deficiency for all proper divisors, since $\sigma(d)/d=\sum_{e\mid d}1/e$ is nondecreasing under divisibility.
2. **Include odd integers.** Write $n=H\cdot m$ with $H=2^k$ and $m$ odd. Start at $k=0$. A pure power of two is deficient. Introduce odd primes in increasing order, trying every positive exponent within the budget. If a prefix reaches or exceeds twice itself in divisor sum, test it as a possible final candidate when abundant with its last prime repeated, then stop extending it. It cannot be a proper divisor of a solution.
3. **Reserve space for the largest prime.** At a deficient prefix $v$ with sum $S=\sigma(v)$, a next prime $r$ must satisfy $vr^2\le B$. Either it is the largest prime and repeats, or a still larger prime repeats. All needed odd primes are therefore at most $\lfloor\sqrt B\rfloor$. After choosing $r^a$, recursion to a new prime requires $vr^a(r+2)^2\le B$. Larger exponents of $r$ are still considered separately.
4. **Check the maximal proper divisors.** For each exact prime power $r^a$ in the candidate, multiplicativity gives $\sigma(n/r)=\sigma(n)-[\sigma(n)/\sigma(r^a)]r^a$. Reject if any maximal proper divisor fails strict deficiency.

## Two ways to bound the unfinished product

[Python](search.py) skips primes at most $M=2H-1$ for the first odd prime. Indeed, if that prime is $p\le M$, then $\sigma(Hp)=M(p+1)\ge2Hp$ and $Hp$ is proper because the largest prime repeats. Thus the root condition $H(2H+1)^2\le B$ suffices even for $H=1$.

For a next prime $r$, let $t$ be the largest integer with $vr^t\le B$. The remaining product has at most $t-1$ distinct primes because the largest repeats. Each contributes a factor strictly below $r/(r-1)$ to the divisor-sum ratio. Abundance therefore requires

$$
S>2v(1-1/r)^{t-1}\ge 2v(1-(t-1)/r),
\qquad r(2v-S)<2v(t-1).
$$

Once the last strict inequality fails, it also fails for larger $r$ since $t$ cannot increase. The program finds $t$ by integer multiplication.

[C++](census.cpp) instead starts at 3 for every power of two $H\le B/9$. It packs consecutive primes starting at $r$ into $B/v$, using each once. This maximizes the number of possible new distinct primes. Replacing each finite prime-power ratio by $s/(s-1)$ for the corresponding smallest available prime $s$ gives an upper bound. If it cannot exceed $2v/S$, no completion works. A later start cannot improve this bound. The sieve reaches 8,400,000, above $\sqrt B$, so it includes every eligible prime.

Both searches use integer arithmetic. In C++ the budget caps each generated product by $B$, and attaching an odd prime power to a deficient prefix gives divisor sum below $3B$. The pruning comparison uses 128-bit arithmetic. The numerator and denominator are each bounded by $2B$ because the product of the packed primes is budgeted. Sieve squares and the next-prime checks fit in 64 bits.

## Independent subset-sum checks

* Python tests $E=\sigma(n)-2n$. For every candidate $E<n$ because deleting a prime leaves a deficient number and restoring it increases the divisor-sum ratio by at most $1+1/r\le3/2$. Complementation in the proper divisors makes the test equivalent to hitting $n$. A greedy success is decisive. On failure the program tries inclusion and exclusion with a prefix-sum bound or exact bitset dynamic programming.
* C++ targets $n$ directly, trying exclusion first. Each output line gives $n$ followed by distinct proper divisors summing to $n$, or just $n$ if the search failed.
* [The checker](verify.py) compares candidate **sets**, rejects duplicate or missing rows and verifies every summand, including divisibility, distinctness and total. A sieve through 100,000 provides a small control free of the recursive pruning rules. For the sole survivor it directly factors the integer, checks all 65 proper divisors are deficient and finds the adjacent attainable sums around the excess. Its nonrepresentability also follows from the [short proof](README.md).

| Stage | Count |
| --- | ---: |
| Deficient prefixes visited by Python | 409,704 |
| Abundant completions examined by Python before checking all prime deletions | 28,203 |
| Candidates with every proper divisor deficient, both programs | 25,600 |
| Explicit representations verified | 25,599 |
| Survivors including the upper endpoint | 1 |

These certificates prove rejection of the listed candidates. Completeness of the candidate list relies on the enumeration. See [the recorded run](VERIFICATION.txt).
