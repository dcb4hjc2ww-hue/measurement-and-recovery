# Matching prime bands for Erdős 470(ii)

**Gregory Fairweather · Regis University · 25 December 2026**  
AI-assisted review draft. No priority claim or institutional endorsement.

**The question remains open.** This package proves a way to certify families of primitive weird numbers. The step from a finite collection of families to infinitely many remains conditional.

## Latest result

[Four nearby primes and the cost of a miss](Outer.md) tests up to four pairs per label. A miss forces two prime-free intervals across fixed boundaries. The resulting **conditional** threshold for the local sum of squared gaps rises from 1/32 to 1/13. We do not know whether the primes meet this requirement infinitely often.

[Lean](Outer.lean) verifies the margin identities in inequality form, the primitive-weird certificate, the example 33,736,064 and the weighted square bound. The accompanying note proves the placement and limiting argument on paper. The [replay](outer-results.json) finds 14,819 successful labels across three methods, up from 11,818 using only the ordered-score test. These are counts of search labels, not distinct numbers.

## Previous result

[What a missed prime pair costs](Adaptive.md) uses the stronger ordered-score test already proved in this package. Each failure forces empty intervals whose lengths must fit into the nearby prime gaps. In 97 finite windows, a new test that looks only at the largest gaps certifies at least one match in 40 windows. A [sharpness example](Sharpness.md) shows exactly why the overall density of primes alone cannot settle this question.

[Adaptive.lean](Adaptive.lean) formalizes the finite inequalities under explicit gap-capacity hypotheses. The [new audit](adaptive-verification.json) records 12 additional declarations and rechecks the original ordered-pair implication. The placement of the intervals, the limiting arguments and the example for general sequences are written proofs. **We still need matches at unbounded exponents.**

## What counts as a complete proof?

A weird number is abundant, yet no subset of its proper positive divisors sums to it. It is primitive if none of its proper divisors is weird. A complete affirmative solution of [part (ii)](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii) must produce a primitive weird number above every bound. An unconditional proof that all primitive weird numbers are bounded would settle it negatively. [Part (i)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/470.lean#L38-L48) separately asks whether any weird number is odd. All constructions here are even.

## One label, two independent tests

Let k ≥ 1, x = 2^(k+1) − 1, p = 2x−u and q = 2x+v. Require p and q prime, 0 < u < x−1, v > 0. Give both primes a score

    W(n) = (n−2x)² / [2(n−x)].

For an integer t, mark a left hit when t+1/4 < W(p) < t+1/2. Mark a right hit when t < W(q) < t+1/4.

**Proved in Lean.** A shared hit gives a primitive weird number 2^k p q. More generally t < W(q) < W(p) < t+1/2 suffices. An unbounded sequence of exponents with shared hits would prove part (ii). It is enough to show the two hit counts, counting distinct labels in the same finite pool, add to more than the size of that pool.

**Missing.** Prove shared hits for arbitrarily large k, or settle the original question by another method. A proof using this route can skip as many exponents as needed. This is a sufficient construction, so disproving it would leave the original problem open.

## Why it works

Put E = x(p+q+1)−pq, the excess of the sum of divisors over twice the number. Let h = (u−v)/2 + t, an integer because the primes are odd. The score inequality W(p)>W(q) gives x(v−u)<uv after factoring out u+v. Hence

    (v−u)(x−u) < u² < (2t+1)(x−u),

so v−u ≤ 2t and h ≥ 0. The two strict margins are

    E−x−hq   = v² − 2t(x+v) + hv > 0,
    (h+1)p−E = (2t+1)(x−u) − u² + hu > 0.

Every candidate sum c+ap+bq with nonnegative integers a,b,c and c≤x is too small if a+b≤h and too large otherwise. The established two-prime divisor criterion in [Solution.lean](Solution.lean) now gives the conclusion. [Bands.lean](Bands.lean) checks the identities, parity, inequalities, counting argument, infinitude implication and an example.

## What the finite tests established

[check.py](check.py) scans k = 5 through 25, restricting t to [T,2T) with T = ceil(√x). It found 9,188 matched prime pairs and verified both strict margins for every pair. For k ≤ 11 it also compared the prime lists with trial division and tested for representations directly. [Full results](results.json).

| k | Label pool | Left hits | Right hits | Shared labels | Matched prime pairs |
|--:|--:|--:|--:|--:|--:|
| 8 | 23 | 1 | 3 | 0 | 0 |
| 11 | 64 | 7 | 12 | 1 | 1 |
| 24 | 5,793 | 2,888 | 3,004 | 1,474 | 2,224 |
| 25 | 8,192 | 4,438 | 4,540 | 2,525 | 4,320 |

At k = 8 the left hits label 39, while the right hits 23, 43 and 44. At k = 25 the two counts force at least 786 common labels even before comparing the lists. Lean verifies the specific example 2^25 × 133177103 × 135274721 = 604499717087532853231616.

## Two analytic leads for review

1. [Separate prime counts](Separate-counts.md) derives an asymptotic count on each side from published estimates. Neither total alone determines where the labels overlap.
2. [The cost of a missed match](Gap-cost.md) gives a sufficient bound on the sum of squared prime gaps near the center. Failure at every label 1 through N forces a lower bound proportional to x times a harmonic sum. The upper bound needed at arbitrarily large exponents is open here.

These two arguments are written mathematics. The original Lean audit covers the six declarations listed in [verification.json](verification.json).

[gaps.py](gaps.py) conservatively rounded the gap estimate for 97 choices of k and N. Two were sufficient, both at k = 31, with N = 1 and N = 8. The other 95 outcomes are inconclusive. Direct enumeration at k = 31 and t = 1 found 442 left primes and 481 right primes. All 212,602 pairs passed the margin test. These are additional finite checks, separate from the first scan. [Gap results](gap-results.json).

## Replay

Use the pinned Lean toolchain and dependencies. Use Python 3.10 or newer with only the standard library. The default Lake target builds the original modules. The next command also checks the extension. Leave assertions enabled.

~~~sh
lake build
lake env lean -o Adaptive.olean Adaptive.lean
lake env lean -o Outer.olean Outer.lean
LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)" leanchecker -v Outer
python3 -B outer_scan.py > replay-outer.json
cmp outer-results.json replay-outer.json
python3 -B check.py > replay.json
cmp results.json replay.json
python3 -B gaps.py > replay-gaps.json
cmp gap-results.json replay-gaps.json
python3 -B replay.py > replay-adaptive.json
cmp adaptive-counts.json replay-adaptive.json
python3 -B adaptive_gaps.py > replay-budget.json
cmp adaptive-gaps.json replay-budget.json
~~~

## Lineage and scope

- Gregory Fairweather proposed mirror comparisons, folding and retaining only the distinctions an observation can still detect. Here the critical distinction is *which label* each side hits. The Catholic Source Mathematics Model motivated separating the end sought from sufficient means. The proofs rely on the stated mathematical hypotheses. AI tools assisted with derivation, programming, verification and drafting.
- The two-prime family and the divisor-sum criterion have prior literature, including [Pajunen](https://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf) and [Iannucci](https://arxiv.org/abs/1504.02761). [Melfi](https://doi.org/10.1016/j.jnt.2014.07.024) developed a nearby-prime construction. The [existing Left to Solve step](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii.R3.H2) also seeks unbounded prime witnesses.
- [Amato, Hasler, Melfi and Parton](https://hexagonmath.org/pdf/2612.06524v1) give a different conditional construction assuming the Riemann hypothesis. It does not discharge the unconditional target here.
- The upstream definition comes from Google DeepMind's Formal Conjectures and the adapted Lean criterion from [kevin132046-ui](https://github.com/kevin132046-ui/erdos-470-lean). See [NOTICE](NOTICE) and [LICENSE.upstream](LICENSE.upstream).
- The specific split by scores, coverage test and local gap estimate are presented for review without asserting novelty. This is a standalone research package. No submission to Left to Solve is claimed.

