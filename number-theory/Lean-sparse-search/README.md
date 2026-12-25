# How large a multiplier do you need to identify a power of two?

Gregory Fairweather · Regis University · AI-assisted mathematical research

Choose a hidden number from a known finite list of distinct powers of two. For each test, choose a positive odd multiplier v up to a cap M. Multiply the original hidden number by v and ask whether the sum of all positive divisors of the product is at most twice the product. Equality counts as a pass.

**With three or more choices, raising only the largest power leaves both the minimum multiplier cap and the optimal test count unchanged.** Among two-choice lists, exactly one pair breaks the rule.

## A three-number example

For every b > 2, the same two tests distinguish **1, 4 and 2ᵇ**.

| Hidden number | Multiply by 3 | Multiply by 7 |
| --- | --- | --- |
| 1 | Pass | Pass |
| 4 | Fail | Pass at equality |
| 2ᵇ | Fail | Fail |

The middle entry works because 4 × 7 = 28 and σ(28) = 56. No smaller cap than 7 works, even with unlimited tests. Inserting 2 into the list raises the minimum cap to 9, because 1 and 2 then need to be separated.

## The one exception

Replace the largest power by any larger power of two. Every feasible search stays feasible at the same cap, number of rounds and test budget. An impossible search becomes possible **exactly** when the original list is **{1, 2}**, there is at least one test, and **3 ≤ M ≤ 8**. This is the content of [move_largest, first_pair and move_gain](DivisorProbe.lean) for positive caps and positive numbers of rounds.

The cap drops from 9 to 3. For 1 versus 2, each allowed multiplier below 9 gives two passes. Multiplier 9 gives a pass for 9 and a failure for 18. Their divisor sums are 13 and 39. In contrast, multiplier 3 separates 1 from every 2ᶜ with c ≥ 2. Its divisor sum is 4, while σ(3 × 2ᶜ) = 4(2^(c+1) − 1) exceeds 6 × 2ᶜ by 2^(c+1) − 4.

## The exact criterion

Let S be the exponents, with at least two elements. Write a for the second largest, b for the largest. For M ≥ 1 and r ≥ 1 rounds, let B be the total worst-case budget. Write B = qr + t, where 0 ≤ t < r.

[`DivisorWindow.sparse_search`](DivisorProbe.lean) proves that identification is possible **if and only if** all three conditions hold.

1. An odd prime between 2^(a+1) − 1 and M exists, endpoints included.
2. If 0 and 1 both belong to S, then M ≥ 9.
3. |S| ≤ (q+1)^(r−t) (q+2)^t.

The first two conditions say which inputs the available tests can distinguish. The last counts how many answers a search can use. For zero or one candidate no distinction is needed. The standalone [`OddProbe.sparse_iff` and `OddProbe.three_powers`](OddProbe.lean) prove the arithmetic part over Mathlib.

## Thirty-two consecutive choices

For 1, 2, 4, …, 2³¹ the minimum cap is **2,147,483,647**. With that cap the optimal budgets are

| Rounds | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Minimum worst-case tests | 31 | 10 | 7 | 6 | 5 |
| One optimal schedule | 31 | 3 + 7 | 2 + 2 + 3 | 1 + 1 + 2 + 2 | 1 + 1 + 1 + 1 + 1 |

In two rounds, first locate one of four groups of eight, then test its seven boundaries. A 5 + 5 schedule also has enough capacity. Answers within a batch arrive together.


## More general search results

[DivisorProbe.lean](DivisorProbe.lean) imports [OddProbe.lean](OddProbe.lean). The general search results use the namespace `DivisorWindow`.

**Counting tests.** Fix a nonempty finite window W of positive integers, a finite set S of indices, and a chain m of positive integers in which each later member is a proper multiple of each earlier one. A test chooses a fresh positive multiplier v with no prime factor at most K. It returns one bit for the unknown i ∈ S,

> pass if and only if σ(m(i)·v·w) ≤ 2m(i)·v·w for every w ∈ W.

Here σ sums all positive divisors. The multiplier 1 is allowed. A candidate fails initially if it fails at v = 1. A batch returns the labelled set of passing tests. The next batch and its size may depend on all earlier outcomes.

For r > 0 rounds with a total budget of B tests on every path, write B = ar + t with 0 ≤ t < r. Then `search_iff` gives the exact criterion

> At most one candidate fails initially, and |S| ≤ (a+1)^(r−t) (a+2)^t.

`exact_batch_capacity` replaces the bound by the product of b+1 over prescribed batch sizes b. Zero-size batches are allowed. With zero rounds, at most one candidate is possible. `searchable_correct` verifies a Boolean decision procedure assuming the supplied chain and window are valid. Its direct divisor enumeration is intended for small inputs.

**Restricting multipliers.** Add any fixed rule P on individual multipliers that permits 1. By `restricted_iff`, the previous budget remains attainable exactly when the unrestricted search is feasible and the restricted tests can distinguish every pair. With this ordered family, removing probes can destroy a distinction, but it cannot make a still-identifiable search cost more tests. The statement concerns a fixed menu available throughout the experiment.

**The sharp size threshold.** Fix W = {1}, K = 2 and the n+1 inputs 1, 2, …, 2ⁿ in powers of two, with n ≥ 1. Use only odd v ≤ M, M ≥ 1. For r ≥ 1, `bounded_binary` requires exactly the count bound above and

> M ≥ 9 and some prime p satisfies 2ⁿ − 1 ≤ p ≤ M.

For n = 31, `thirty_two_bounded` proves the numerical threshold with Mathlib's Lucas–Lehmer test. `thirty_two` proves the five minimum test counts even for arbitrary K without a size cap. Changing K can change the required size. These are worst-case feasibility results. Runtime and the sum of multiplier sizes are separate costs.

## Why it works

1. **Build a cut.** Write I(x) = σ(x)/x. For a passing x, choose w of maximal I among the products x·W. Each proper multiple wd has strictly higher I. The divergence of prime reciprocals lets us push I(w) past 2 with large prime factors. Remove a prime from the least such multiplier. The removed factor is small enough in relative effect that the remaining multiplier v still takes wd above 2. Choosing the prime cutoff sufficiently high gives coprimality and the strict gap. For every u in x·W, I(uv) ≤ I(u)I(v) ≤ I(w)I(v) = I(wv) ≤ 2. This gives `separate_multiple` without assuming every member of W is deficient.
2. **Count outcomes.** Passing sets are nested along the chain. A batch of b tests therefore has at most b+1 distinct outcomes. Conversely, cuts can divide the ordered list into b+1 consecutive groups whenever the initial failures permit it. Following a largest surviving group bounds even a tree with answer-dependent batch sizes. Balancing the batch sizes maximizes the product.
3. **Change the menu.** On any current set, replace each informative test by an allowed test separating its last pass from its first failure. It reproduces the same partition. An uninformative test can be replaced by 1, which can only refine that partition. Induct down the tree.
4. **Find the least odd test.** For odd prime p, input 2ⁱ passes exactly when p ≥ 2^(i+1) − 1. At i ≥ 1 choose the first prime at or above this threshold. Bertrand's postulate puts it below the next threshold. Conversely, any separating multiplier exceeds 1 and each of its prime factors must pass at 2ⁱ, proving minimality even among composites. For 1 versus 2, every odd multiplier below 9 fails to separate the pair, while 9 succeeds. For 1 versus any power at least 4, multiplier 3 suffices. The prime thresholds for positive exponents increase, so the last cut and the exceptional pair 1, 2 control the entire list.

## Reproduce

Run `python3 -B replay.py` for checksum verification, an exhaustive small decision-tree comparison, direct divisor-sum tests, all 132,096 combinations of subsets of exponents 0 through 8 and caps 0 through 257, 119,762 comparisons before and after moving the largest exponent, and the 32-input demonstration. Exactly 42 comparisons gain separation, from seven possible replacements at each of six caps. These comparisons use every allowed multiplier to test distinguishability. The round and budget claims are verified separately. The last of 32 columns is an unqueried identity reference.

For the formal replay, use Python 3.10 or newer, Git, Elan and a prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at the recorded revision with Lean 4.33.1 and built, clean dependencies. Run

```sh
python3 -B replay.py --project /path/to/formal-conjectures
```

The script checks the pins, compiles with warnings as errors, replays the kernel, compares 47 named declarations with [the recorded axiom sets](verification.json), and evaluates six small decisions. No network fetch is required once that environment is prepared. The pins reproduce this review and do not guarantee a pass on a different target branch. Keep these two files together. Earlier modules with overlapping declaration names should remain separate.

## Context and credit

The question grew out of Gregory Fairweather's mirror, folding and probe experiments. His Catholic Source Mathematics Model supplied a methodological question about what an observer can distinguish with the allowed measurements. The proof uses arithmetic and decision trees. AI assisted with derivations, implementation and checking. The affiliation identifies the researcher.

Ordered search in rounds is established work. Compare [Snir](https://doi.org/10.1137/0214051), [Damaschke](https://www.sciencedirect.com/science/article/pii/S0304397519300945), and [Brânzei, Paparas and Recker](https://arxiv.org/abs/2012.00738). Objectives and query models differ. Mathlib supplies [prime reciprocal divergence](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/SumPrimeReciprocals.lean), [Bertrand's postulate](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bertrand.lean) and [Lucas–Lehmer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LucasLehmer.lean). Priority of the specific arithmetic formulation is undetermined.

[The original Erdős 470(i) statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean#L37-L42) asks whether an odd weird number exists. This experiment chooses multipliers and tests nonabundance. It leaves the required proper-divisor subset-sum condition unresolved. This package belongs in independent mathematical review.

