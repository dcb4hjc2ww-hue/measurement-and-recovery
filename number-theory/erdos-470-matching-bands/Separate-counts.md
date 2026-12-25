# Why each side has many primes

Working derivation for independent review, 25 December 2026. This argument uses published analytic estimates. It is separate from the Lean check.

## Statement

Fix 5/8 < α < 0.99. Put Y = x^α, T = ceil(Y²/x), with x → ∞. Restrict the integer labels to T ≤ t < 2T. Count each qualifying prime separately, even if another prime uses the same label. Then **each** of the two counts defined by PrimeBands.Left and PrimeBands.Right is asymptotic to

    (2 − √2) Y / (4 log(2x)).

This includes the scale α = 3/4 used in check.py. There is no assertion about independence or the number of simultaneous matches.

## Derivation

Both scores are values of the same function of the signed displacement z = n−2x,

    W(z) = z² / [2(x+z)].

The left side has z < 0 with fractional part of W in (1/4, 1/2). The right side has z > 0 with fractional part in (0, 1/4). On both sides T ≤ W < 2T is required. Inversion gives the two endpoints at score a as z = a ± √(a²+2xa). On either side the resulting prime search interval has length H = (2−√2+o(1))Y and lower endpoint X ∼ 2x. Rounding endpoints changes a count by O(1). Since Y = o(x), the left prime constraint p > x+1 holds for large x.

Fix any nonzero integer m. Choose a fixed degree d ≥ 2 with (d+1)α < d. Over each of the two search intervals use the polynomial in n

    P(n) = m Σ_{j=2}^d (−1)^(j−2) z^j / (2x^(j−1)).

Uniformly, mW(z) − P(n) = O_{m,d}(Y^(d+1)/x^d) = o(1) by geometric expansion. After shifting n to X+n the quadratic coefficient is

    a₂ = m/(2x) · (1 + O_d(Y/x)).

Indeed, each term of degree j > 2 contributes a relative O_d((Y/x)^(j−2)). For every fixed C and every integer 1 ≤ r ≤ (log X)^C we have |r a₂| < 1/2 for large x and

    H² ||r a₂|| ≥ c_m Y²/x,

where the double bars denote distance to the nearest integer. This grows as a fixed positive power of x. It rules out the exceptional alternative in [Matomäki, Shao, Tao and Teräväinen, Corollary 1.3(ii)](https://arxiv.org/pdf/2204.03754#page=4). The length condition holds by choosing ε smaller than both α−5/8 and 1−α. With e(y) = exp(2πiy), the corollary yields

    Σ_{X<n≤X+H} Λ(n) e(P(n)) = o(H).

Here Λ is the von Mangoldt function. Prime powers of exponent at least two contribute at most O(√x log² x) = o(H). By [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3), the interval has (1+o(1)) H/log(2x) primes. Its hypotheses hold since 17/30 < α < 0.99. Thus replacing log p by log(2x) in the prime sum costs o(H), and replacing P by mW costs o(H) in the weighted sum by the uniform approximation. Dividing through by the total prime weight shows that the average of e(mW) on the primes tends to zero.

This holds for every fixed m ≠ 0. Weyl's criterion, or approximation of the interval indicators above and below by trigonometric polynomials, gives limiting proportion 1/4 on each side, proving the claimed asymptotics.

## What this leaves open

Each label has an offset interval of length O(x/Y) by differentiation of the inverse on [T,2T]. Even the trivial integer count therefore gives at least a constant times T/log x occupied labels on each side. This is insufficient to force overlap.

For example, at k = 8 the prescribed block of 23 labels has left labels {39} and right labels {23,43,44}. The prime sets both exist but never meet at a label in that block. This finite example illustrates the logical issue. It does not refute eventual overlap.

The analytic result above controls the two individual totals Σ Lₜ and Σ Rₜ, where each count records qualifying primes. What the construction needs is Σ LₜRₜ > 0 at unbounded exponents, or some other argument for infinitude. The gap estimate in [Gap-cost.md](Gap-cost.md) offers a different sufficient condition. Neither missing assertion is assumed to be true here.

