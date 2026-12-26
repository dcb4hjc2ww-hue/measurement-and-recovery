# Originality review and credit

Review date 26 December 2026 UTC. **The existence proof is verified. Priority remains unconfirmed.** I found no earlier answer giving this witness or this symmetric construction in the sources checked. This is a bounded literature and data search. A result can appear under different notation, in an unindexed table or in private correspondence.

## Match to the question

Amato, Hasler, Melfi and Parton ask whether a primitive weird number can have its largest prime factor occur at least twice. [Question 5.3, §5, PDF p. 16](https://www.sci.unich.it/~amato/papers/jnt2019.pdf#page=16) · [Journal of Number Theory, 2019](https://doi.org/10.1016/j.jnt.2019.02.027)

In [the Lean file](Question53.lean), `AHMP.question_53` gives natural numbers $n,q$ such that $n$ is primitive weird, $q$ is prime, $q^2\mid n$ and every prime dividing $n$ is at most $q$. The actual witnesses are positive. No external census or prime-distribution hypothesis is an input. Question 5.2 asks for a cube or higher power of an odd prime. Both of our examples have largest odd exponent two.

## What was already known

* **Complement and primitivity.** The 2019 paper gives the two standard reductions in [Propositions 4.1 and 4.2](https://www.sci.unich.it/~amato/papers/jnt2019.pdf#page=13). The unused proper divisors of a representation sum to the excess. For a weird number primitivity is equivalent to every proper divisor being deficient.
* **The gap inequality.** The closest prior proof is Amato, Hasler, Melfi and Parton, [*Primitive weird numbers having more than three distinct prime factors*, Theorem 3.1, part 1 (2016)](https://www.sci.unich.it/~amato/papers/matparma16.pdf#page=3). For a deficient seed $m$ with strictly increasing appended primes $p_1<\cdots<p_s$, their gaps have the form $jp_s+\sigma(m)<E<(j+1)p_1$. This is the same inequality used here. Their hypotheses exclude appending $4091,4099,4099$. Putting a copy of $4099$ inside $m$ would violate $\sigma(m)+1<p_1$ for the remaining factors. The proof here allows the repeated prime and verifies primitivity by the same forbidden representation.
* **Near a power of two.** [Melfi, Theorem 1 (2015)](https://doi.org/10.1016/j.jnt.2014.07.024) uses primes $2^{k+2}-a$ and $2^{k+2}+b$ in a product $2^kpq$, with $b+3<a$ among the assumptions. Our offsets $a=u+1,\ b=u-1$ give $a-b=2$. The second prime is squared in our product.
* **Different quantifiers.** The [manuscript on prescribing the number of distinct prime factors, Theorem 1](https://hexagonmath.org/pdf/2612.06524v1#page=1) assumes RH and constructs numbers with distinct odd prime factors, each occurring once. [Erdős 470](https://www.erdosproblems.com/470) concerns oddness and infinitude. Our two even examples answer neither of those questions. The [Formal Conjectures definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean) provides `Erdos470.PrimitiveWeird`. See [NOTICE](NOTICE).

## Numerical and public-record checks

* [OEIS A273815](https://oeis.org/A273815) lists primitive weird numbers with **any** repeated odd prime. Its [five listed terms](https://oeis.org/A273815/b273815.txt) are all smaller than the witness. Hasler's 2018 comment gives $a(6)\le572\,417\,848\,896\,512$. The witness gives the stronger upper bound **$a(6)\le70\,385\,835\,920\,384$**. Our search does not rule out intervening terms with a smaller prime repeated, so the sixth term remains undetermined by this work.
* The [OEIS A002975 data file](https://oeis.org/A002975/b002975.txt) inspected ended at term 1,161, equal to 1,590,817,681,408. Its range does not reach the witness.
* I checked [the authors' public search repository](https://github.com/amato-gianluca/weirds/tree/master/weirds), in particular [the experiment log](https://github.com/amato-gianluca/weirds/blob/master/weirds/experiments.txt) and [their table for nonsquarefree odd parts](https://github.com/amato-gianluca/weirds/blob/master/weirds/weirds-nosfo-list-by-bigomega.txt). I found no match in those files for the first integer or its paired odd factors. These records are selective. The example has 13 prime factors counted with multiplicity.
* Searches included the problem wording, both decimal witnesses, the prime pairs, and variations of $2^kpq^2$ with “primitive weird”. The [MathOverflow discussion of cubes](https://mathoverflow.net/questions/506281/are-there-primitive-weird-numbers-that-are-multiple-of-a-cube-of-an-odd-prime) concerns a different restriction. Exact-number and topical GitHub issue searches gave no direct match.

## Attribution and release wording

Gregory Fairweather directed the research, including the request to work backward from a required representation, test smaller cases, and separate the original question from adjacent conjectures. His Catholic Source Mathematics Model supplied that organizing perspective. The proof rests entirely on the stated arithmetic and Lean definitions. AI assistance contributed to the mathematical development, implementation, checking and writing. The earlier authors retain credit for the question and the existing proof methods. No institutional endorsement is implied.

Suggested GitHub summary

> We give a Lean-verified affirmative answer to Question 5.3 of Amato, Hasler, Melfi and Parton. We adapt their gap method to a repeated largest prime, derive a sufficient symmetric prime-pair criterion and prove minimality within that construction. Two independent enumerations support global minimality. We welcome references to earlier instances or equivalent results.
