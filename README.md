# What can a measurement recover?

[Download the original 55 files](Fairweather-Measurement-and-Recovery-v2.zip) · Extract the archive before running the checks. The five studies in the first table are inside the archive. The four number theory studies below have their own source directories.

**Gregory Fairweather · Regis University**  
Independent research collection · 21 December 2026

Two different inputs can produce the same observation. To test a shortcut, specify which inputs are allowed, what the observer chooses and what must be recovered. A collision rules out recovery. An explicit inverse, a positive separation or a rank certificate can establish it under the stated assumptions.

| Study | Result | Evidence and boundary |
|---|---|---|
| Folds and reconstruction (`folds/README.md`) | Even-origin squares on a cyclic 2m by 2m array miss exactly m parameters. Adding m selected rectangles recovers them. A finite Hankel array needs just one more endpoint. | Written proofs, Lean lemmas and exact examples. Positive moment sequences can still collide. |
| Arithmetic spectra (`spectrum/README.md`) | Doubling a dyadic period multiplies the arithmetic coefficient by g/2. The three-shift filter suppresses primitive thirds. | Written limit proof, Lean algebra and numerical replay. The final twisted image is a separate calculation. |
| Seven receivers (`receivers/README.md`) | Two controlled phase changes distinguish 64 sign patterns up to reversal with minimum power gap 102. One tunable shell cannot. | Lean checks the finite code and collision witnesses for the specified inputs. |
| Grid matching (`grid/README.md`) | A uniform lower bound of 12 on eventual recurrence order for every width at least five. | Computer-assisted argument with Lean matrix lemmas. The conjectured exponential rate remains open. |
| Ordered divisors (`number-theory/README.md`) | A prime-power factor reduces a search for two ordered indices to a smaller divisor test. | Lean equivalence under explicit hypotheses. No general weird-number existence conclusion. |

## Four number theory studies · 25–26 December 2026

These AI-assisted research notes include Lean sources and reproducibility instructions. Each directory specifies its own dependencies and checks. The results are offered for review without a claim of priority.

- [A primitive weird number whose largest prime factor is squared](number-theory/ahmp-question-53/) answers Question 5.3 of Amato, Hasler, Melfi and Parton. Lean verifies that 70,385,835,920,384 is primitive weird and that its largest prime factor, 4099, occurs twice. A separate computational search checks all smaller candidates.
- [Delayed loss of weirdness](number-theory/delayed-weirdness-6067/) proves that for every bound there is a starting number whose first failure of weirdness under repeated multiplication by 6067 comes later than that bound. The starting number can change with the bound.
- [Identifying a hidden power of two](number-theory/Lean-sparse-search/) gives an exact criterion for a finite list, odd multiplier cap, round count and test budget. Raising the largest power can improve feasibility only for the original pair {1, 2}.
- [Matching prime bands for Erdős 470(ii)](number-theory/erdos-470-matching-bands/) proves a sufficient condition and supplies a finite computation. The missing step is to show that matches occur at unbounded exponents. Neither part of Erdős 470 is claimed solved.

## Combinatorics · 28 December 2026

[Every time through a quarter of the cube](combinatorics/hypercube-interval/) · [Four-page proof](combinatorics/hypercube-interval/Hypercube-Interval.pdf) · [Lean theorem](combinatorics/hypercube-interval/Interval.lean)

For every dimension $d\ge 2$, a minimum zero forcing set in the binary cube can finish in exactly **any chosen number of parallel rounds from 1 through $2^{d-2}$**. A reflected Gray order gives an explicit construction. This answers the interval question in [Brimkov, Cameron and Grubbs, Section 6](https://arxiv.org/pdf/2507.10826#page=17). Whether all times above this range up to the true maximum occur remains open. The proof and Lean sources are available for independent review.

[Full seven-cube enumeration for independent review](combinatorics/q7-square-free-orbits/enumeration/) · [Download source and certificates](combinatorics/q7-square-free-orbits/Q7-enumeration-source.zip)

For Minamoto’s Open Problems 3 and 4, the computer-assisted count gives **1,422 symmetry classes** of 304-edge square-free subgraphs of Q₇. Every graph has 32 vertices of degree four and 96 of degree five. The proof compares a count of marked graphs with the contributions of the representatives. C++ and Python check the enumeration. Lean checks selected lemmas.

[One move beyond the seven-cube catalogue](combinatorics/q7-square-free-orbits/one-move/) gives an explicit answer to the coverage part of [Minamoto’s Open Problem 3](https://arxiv.org/pdf/2603.29127v5#page=50). Replacing three edges at one vertex with three others produces a 304-edge square-free graph outside all 180 reference classes. Lean checks the example and its separation. A separate computational certificate establishes **at least 1,422 classes**. Single-vertex exchanges reach exactly 735 from the catalogue. All six additions to the earlier list are isolated under this rule.

[Earlier study](combinatorics/q7-square-free-orbits/) · [Two-page proof of the original counterexample](combinatorics/q7-square-free-orbits/Antipodal-test-Q7.pdf) · [Shortest paths](combinatorics/q7-square-free-orbits/one-move/paths/reachability.csv)

## Where the threads meet

In the grid problem the observer has only ordinary free-boundary totals. A detector that separates inputs after we change the phases answers a different question. The positive-moment collision in the first study explains why generic measurement recovery alone cannot finish the grid proof. The needed step is to prove that the actual next grid vector lies outside the span of its predecessors at every target size.

Earlier companion work includes [integer distances at the first fold](https://github.com/dcb4hjc2ww-hue/folded-distances) and [the St. Thomas Aquinas all-width conjecture](https://github.com/dcb4hjc2ww-hue/aquinas-all-width). The first studies distances on a torus. The square-window results here concern sums of entries.

## Reproducing the original five studies

See the declaration index (`THEOREMS.md`). Each Lean file is a separate example. Some reuse names and should not be imported into one namespace. Run the commands below from this directory with a built Mathlib v4.36.0 project, Lean 4.36.0, Python 3.10 or later with NumPy and a C++17 compiler supporting __builtin_popcount. Keep assertions enabled.

    bash verify.sh /absolute/path/to/built-mathlib-project

The script works on temporary copies for the numerical checks. Floating-point results may differ in their last digits. The package does not require the original artwork or access to research notebooks.

## Credit

Gregory Fairweather proposed the questions about folded grids, skipped measurements, mirror symmetries, layered spectra and translating seven dwellings into integer shells. AI assistance contributed mathematical formulations, derivations, software, verification and drafting. The philosophical method draws on [Aquinas, Summa Theologiae I–II, q. 14, a. 5](https://www.newadvent.org/summa/2014.htm#article5). The seven dwellings draw on Teresa of Ávila, *Interior Castle*, First Mansions, chapter 1. These sources motivate questions. The proofs use the stated mathematical assumptions. No institutional endorsement, physical detection, historical priority or peer review is claimed.

## Supplement

Shifted boundaries (`folds/skew/README.md`) gives a general recovery formula and an integer inverse. Run `python3 folds/skew/check.py` separately. Written proof and 128 finite checks.

Archive SHA-256 `bfc251b1ec485ed141bbc08107035f58d9c28b5655a1a32207c874d6e4d363d2`
