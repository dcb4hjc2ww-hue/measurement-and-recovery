# Square-free subgraphs of the seven-cube

Gregory Fairweather · Regis University · 28 December 2026

## Full enumeration for independent review

[Read the proof and census](enumeration/) · [Download the source and certificates](Q7-enumeration-source.zip) · [See the marking argument](enumeration/Q7/PROOF.md)

The count gives **1,422 symmetry classes** and **265,245,120 labelled graphs** with 304 edges and no four-cycle. All 180 public examples occur in distinct classes. The other 1,242 classes were absent from that sample. Every graph has exactly 32 vertices of degree four and 96 of degree five.

Extract the archive and enter `Q7-enumeration`. Run `python3 -B Audit/check_maps.py` to verify the explicit maps. Run `JOBS=4 bash reproduce.sh` to rebuild the count and construction. The proof uses computation, with selected lemmas checked in Lean. Independent replication is welcome.

Archive SHA-256 `d60326d6a284813334f9c964bc182373137e4e124f950a045d18d3bf91cf61fe`

## Earlier results

**[28 December update · one move beyond the catalogue](one-move/)**

A single exchange at one vertex gives an explicit counterexample starting from a listed graph. The new certificates match every earlier row to a graph in the larger list and raise the lower bound from 1,416 to **1,422**. Exactly 735 classes are reachable from the 180 published representatives by repeated single-vertex exchanges. The full enumeration above addresses the exact total.

## Original study of 27 December

**The published list misses a class.** Opposite vertices in our example always have different sets of incident directions. In every listed graph some opposite pair agrees. This single test settles the coverage question in [Minamoto, Open Problem 3](https://arxiv.org/pdf/2603.29127v5#page=50). That example alone gives no exact count. The seven-cube result does not settle the asymptotic [Erdős problem 86](https://www.erdosproblems.com/86).

**[Two-page research note](Antipodal-test-Q7.pdf)**

1. [Start with the counterexample](Coverage.md). Its validity and separation can be checked without the large search.
2. [How the construction works](Four-switches.md) classifies one fixed crossing pattern.
3. [The earlier census](Census.md) certifies a lower bound of 1,416 classes. The minimum-direction cases 40 and 41 use the published [extremal bounds](https://arxiv.org/pdf/2611.27284v3#page=2).
4. [The degree question](Degrees.md) gives necessary conditions for a counterexample to Open Problem 4. The enumeration above now checks the degree sequence for every class.
5. [Balanced splits at 42](Balanced.md) covers all 433 classes admitting a 131+131 minimum split. The result refines the scope of the census without increasing its count.

The [upstream MIT license](UPSTREAM-LICENSE.txt) applies to Minamo Minamoto's reference material. The dataset provenance and pinned source links are given below.

Fairweather proposed comparing mirror pairs and folding into layers. The antipodal test, derivations, code and checks were developed with AI assistance. This draft does not claim priority beyond the cited comparisons. Minamoto supplied the public data, including the 180 representative classes. The published authors retain credit for their results.

## Reproduction

Use a fresh working copy with Python 3.11+, assertions enabled and C++17. Run `python3 -B Antipodes.py` for the quick test. Run `bash replay.sh` for the larger certificate and inclusion checks. Run `bash check.sh` with Lean and leanchecker 4.33.1 for the finite formal checks. The Lean comparison covers the 180 encoded representatives. Input provenance, the direct scan of 19,866 entries and the census search are separate checks.

For direct comparison against [the pinned public files](https://github.com/minamominamoto/c4free-hypercube/tree/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b), run the following in the working copy.

```bash
set -e
mkdir -p private
base=https://raw.githubusercontent.com/minamominamoto/c4free-hypercube/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b
for f in q7_orbit_witnesses.json q7_orbit_census.json; do
  curl -fsSL "$base/$f" -o "private/$f"
done
for n in 1 2 3; do
  curl -fsSL "$base/q7_edges_304.jsonl.part$n" -o "private/raw$n"
done
bash replay.sh
```

## Optional search reconstruction

The following longer run regenerates files. Work in a disposable copy. The lower bound can be checked directly from master.csv without retracing this discovery route.

```bash
set -e
mkdir -p private
for a in orbits stars closure Small Six AuditSmall Seven Holes Merge Bridges planes Blocks; do
  c++ -std=c++17 -O3 "$a.cpp" -o "private/$a"
done
private/orbits
private/stars
private/closure neighbors.csv 3 30000 closed.csv
private/Small 54
private/Six 131
private/AuditSmall
python3 Facets.py
private/Seven 40
private/Seven 41
private/Holes
private/Merge union.csv neighbors.csv closed.csv min40.csv min41.csv
private/closure union.csv 3 20000 extras.csv
private/Merge master.csv union.csv extras.csv
private/Bridges min40.csv min41.csv
private/planes master.csv 1 30000
private/planes master.csv 2 30000
private/Blocks master.csv 3 1416 master3.csv 0 55 250000
bash replay.sh
```
