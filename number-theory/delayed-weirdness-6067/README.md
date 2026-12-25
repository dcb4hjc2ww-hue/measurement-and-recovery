# Arbitrarily delayed loss of weirdness at a fixed prime

Gregory Fairweather · Regis University · AI-assisted research · 16 December 2026 · AMDG

**There is no uniform finite stopping time.** A weird number is abundant, yet no subset of its distinct proper divisors sums to it. Fix the prime 6067. However long you wait, there is a starting number that remains weird through that many multiplications by 6067 and first becomes pseudoperfect later. Every subsequent term is pseudoperfect.

Read the [paper](paper.tex), the [exact statement](DelayedFailure.lean) and the [independent checker record](external-delay.json). The paper gives a separate example with first failure at exponent 100. The uniform theorem makes no claim that every exponent can be prescribed.

## What to check

Read the theorem at the end of DelayedFailure.lean. It quantifies over every natural K and produces a base m and first failing exponent k > K. It uses Mathlib's Nat.Weird and Nat.Pseudoperfect. The same prime 6067 works for every K. The base varies with K and need not be primitive. No restriction on the size of the base is asserted.

1. PrimePowerLifts.lean proves persistence for the seed 4030 at primes 6067 and 8011. Only the first is used. The independent example about 70 now lives in [Seventy.lean](Seventy.lean). The main proof no longer imports its witness table.
2. WeirdInterval.lean proves the sufficient coprime multiplier inequality.
3. DelayedArithmetic.lean proves that a repunit of sufficiently large prime length meets it.
4. DelayedWitness.lean builds representations with deficit one and fills the gap.
5. DelayedFailure.lean combines these results and extracts the first failure.

The general lemmas `Delayed.persist` and `Delayed.firstFailure` need only a positive multiplier. Once a pseudoperfect term occurs, all later terms stay pseudoperfect. If the first K + 1 terms are weird, the least such witness therefore determines the exact cutoff. The construction of the delayed examples still uses the prime hypotheses of `Delayed.arbitrary_delay`.

The formal statement is Delayed.unbounded_first_failure. The more general intermediate theorem is Delayed.arbitrary_delay. Proofs use the standard axioms propext, Classical.choice and Quot.sound. The independent arithmetic examples in the last part of the paper are separate from these theorems.

## Reproduce

This archive contains source, with no precompiled objects, downloaded libraries, credentials or machine-specific paths. From its extracted directory, with Python 3.9+ and a POSIX shell available, run

    python3 -B verify_files.py
    python3 -B delay_certificate.py

The second command requires no third-party package when run without arguments. It checks the nine recorded examples with exact integers and prints the first failing exponent, coefficient, number of decimal digits of the prime and witness size. The release checker rejects optimized Python and positional arguments. It only reads the example file.

Lean 4.36.0 is pinned by lean-toolchain. The root manifest pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and records its dependencies. If you already have matching dependencies built under .lake/packages, no download is needed. On a new machine, use a standard Lean installation with elan and Git. From the extracted folder, the usual networked dependency setup is

    lake exe cache get

Keep the supplied lockfile. Once dependencies are available, run

    sh verify.sh --independent

The script checks hashes, builds the five main sources and the separate example into a fresh hidden folder, replays each with leanchecker and runs the standard-library examples. With --independent it also uses leanexport and con-ron --verified --jobs=1 on the dependency closure of the main theorem. If those optional executables are unavailable on a platform, sh verify.sh runs the primary checks alone. Temporary proof files and logs stay in a fresh .proof-replay folder with a unique suffix. Do not run a second copy against an incomplete extraction.

The included verification records are from the author's environment. They do not replace replay. The manifest checks consistency within a copy and does not establish authorship. A passing proof checker validates the Lean statement. Read the statement and the paper to confirm that they express the intended question. No claim of priority or peer review is made.


## Attribution

Gregory Fairweather developed the Catholic Source Mathematics Model. Its question about when a search can legitimately stop motivated this formulation. The proof uses divisor sums and exact inequalities. The paper credits the mathematical sources, including Benkoski and Erdős, and explains the role of AI in exploration, formalization and editing. Affiliation does not imply endorsement.
