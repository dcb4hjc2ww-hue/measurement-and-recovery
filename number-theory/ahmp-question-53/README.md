# A primitive weird number whose largest prime factor is squared

Gregory Fairweather · Regis University · 26 December 2026

**Yes.** The following integer answers [Amato, Hasler, Melfi and Parton, Question 5.3](https://www.sci.unich.it/~amato/papers/jnt2019.pdf#page=16).

$$
N=70\,385\,835\,920\,384=2^{10}\cdot4091\cdot4099^2.
$$

A *weird* number is abundant, yet no subset of its distinct proper divisors sums to the number. It is *primitive* if none of its proper divisors is weird. Here the largest prime factor is 4099, and it occurs twice.

## A short proof

Both 4091 and 4099 are prime by trial division through 64. Write $\sigma$ for the sum of all positive divisors. Multiplicativity gives

$$
\sigma(N)=2047\cdot4092\cdot(4099^2+4099+1)=140\,771\,671\,887\,924.
$$

Thus $N$ is abundant with excess $E=\sigma(N)-2N=47\,156$. If some proper divisors summed to $N$, the unused ones would sum to $E$.

Every subset sum of divisors has the form $x+4091y+4099z$ with $x,y,z$ nonnegative integers and $x\le 2047$. Indeed, the powers of two sum to 2047. Assign each other divisor to one of the odd primes dividing it.

* If $y+z\le 11$, the sum is at most $2047+11\cdot4099=47\,136$.
* If $y+z\ge 12$, the sum is at least $12\cdot4091=49\,092$.

**The excess lies strictly between these bounds.** In fact both endpoints are attainable. For the lower endpoint take all powers of two through $2^{10}$ together with $4099, 2\cdot4099, 8\cdot4099$. For the upper one take $4\cdot4091, 8\cdot4091$. Hence $N$ is weird.

For primitivity it suffices to test the maximal proper divisors. For $r=2,4091,4099$ respectively, the deficits $2(N/r)-\sigma(N/r)$ are $34\,384\,849\,868$, $8\,409\,101$ and $2\,032$. All are positive. Every proper divisor divides some $N/r$, and $\sigma(m)/m$ is nondecreasing under divisibility because it equals the sum of reciprocals of divisors. Thus all proper divisors are deficient. This proves the claim.

## What the formal proof covers

The [Lean file](Question53.lean) proves the existence statement unconditionally via a [general construction](CONSTRUCTION.md). Its primitivity argument uses the same forbidden sum as the weirdness argument.

| Lean declaration in `AHMP` | Result |
| --- | --- |
| `question_53` | There exist $n,q$ with $n$ primitive weird, $q$ prime, $q^2\mid n$, and every prime divisor of $n$ at most $q$. |
| `witness_53` | The explicit integer above, with $q=4099$. |
| `gap_criterion` | A sufficient gap test for $2^k p q^b$ with primes $p<q$ and $b\ge 1$. |
| `symmetric_pair`, `second_example` | A prime-pair construction and a second example $2^{14}\cdot65519\cdot65551^2$. |
| `symmetric_minimum` | The first example is the smallest in this construction. |

**How small can it be?** Two [exhaustive programs](SEARCH.md) found no smaller example among all positive integers. They agreed on 25,600 candidates through $N$, including $N$ itself. Each of the other 25,599 has a verified sum of distinct proper divisors. This global minimum is a computational result. The Lean minimum concerns the construction alone.

## Reproduce

Use Lean and Lake via elan, Python 3.9 or later, and, for the full search, Clang or GCC with C++17 and 128-bit integer support. The toolchain and Mathlib are pinned to v4.33.1. From a fresh checkout, fetch the dependencies and compiled Mathlib cache once, then run the checks.

```sh
lake exe cache get
bash check.sh --search
```

Omit `--search` for Lean compilation, kernel replay and direct witness checks. For the numerical checks alone, see [SEARCH.md](SEARCH.md). See the [verification record](VERIFICATION.txt) and [prior work and credit](PRIOR_ART.md).

The existence proof answers the authors' Question 5.3. The infinitude and odd-number questions in [Erdős problem 470](https://www.erdosproblems.com/470) remain separate. This release makes no claim of priority.
