# The cost of a missed match

Gregory Fairweather · Regis University · 25 December 2026  
Working argument for review. This analytic extension has not been formalized in Lean.

## A sufficient bound on ordinary prime gaps

Let x = 2^(k+1) − 1, and choose any integer N with 1 ≤ N ≤ x/16. Cut the interval

    I = [2x − 3√(xN), 2x + 3√(xN)]

at every prime in its interior, including both endpoints as cut points. If the lengths of the resulting pieces are g₁,…,gₘ, write M(I) = Σ gᵢ². Thus gaps at the edges are clipped to I.

**Claim.** If there is no shared label 1 ≤ t ≤ N for the two prime tests in Bands.lean, then

    M(I) ≥ (x / 256) (1 + 1/2 + … + 1/N).

Consequently, a strict inequality in the other direction along any unbounded sequence of k proves infinitude in Erdős 470(ii). For instance, take N = floor(√x). The estimate M(I) = o(x log x) on an unbounded subsequence would suffice. Even liminf M(I)/(x log x) < 1/512 would suffice with this N. The required upper bound is **unproved here**. This statement concerns intervals at specified centers. A bound averaged over arbitrary centers cannot simply be substituted.

## Proof

Write F(u) = u²/[2(x−u)] and G(v) = v²/[2(x+v)] for positive offsets with u < x. Their increasing inverses on positive arguments are

    U(a) = √(a² + 2xa) − a,    V(a) = √(a² + 2xa) + a.

For each t the eligible primes lie in two open intervals

    Pₜ = (2x − U(t+1/2),  2x − U(t+1/4)),
    Qₜ = (2x + V(t),      2x + V(t+1/4)).

A prime in each interval gives the same t by construction. The two collections of intervals are mutually disjoint, since the scores increase with offset and their prime positions lie on opposite sides of 2x.

For 1 ≤ t ≤ N and t ≤ a ≤ t+1/2, we have a ≤ 3t/2 and t ≤ x/16. Hence

    a² + 2xa ≤ (3 + 9/64)xt < 4xt,
    U′(a), V′(a) ≥ (1/2)√(x/t) − 1 ≥ (1/4)√(x/t).

Both offsets are less than 3√(xt), and U(a) < 2√(xt) ≤ x/2. Thus every interval is inside I and every left prime satisfies p > x+1. Each interval has length at least √(x/t)/16.

If no t matches, select one empty interval at each t. These disjoint open intervals contain no prime, so each fits in one gap of the partition. Several may fit in the same gap. The sum of their squared lengths is at most the square of their total length, which is at most the square of that gap's length. Summing over gaps gives the claim. The same argument bounds the harmonic weight of any subset of missed labels by 256 M(I)/x.

The strict reverse inequality gives a match. Apply PrimeBands.split. Taking k unbounded then invokes PrimeBands.infinite_if. Since Σ_{t≤N} 1/t = log N + O(1), the liminf statement follows.

## Scope

The numerical constant is conservative. The argument tests *failure of this construction*. A missed label does not exclude other primitive weird numbers, whether at the same exponent or elsewhere. The sufficient gap estimate is an alternative research target. It is not a result about the actual distribution of primes.

The motivation is Gregory Fairweather's mirror and folding question, namely which information must survive when we compare two sides. The lost information is the shared integer label. This argument assigns an explicit cost to losing it. The Catholic Source Mathematics Model guides the distinction between the desired conclusion and the sufficient means. All mathematical inferences are given above.

