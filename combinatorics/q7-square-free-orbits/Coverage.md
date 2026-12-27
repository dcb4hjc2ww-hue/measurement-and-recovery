# A missing symmetry class of maximum square-free seven-cubes

Gregory Fairweather · Regis University  
Research draft with computational assistance · 27 December 2026

## Question and answer

Take the 128 binary strings of length seven. Join strings that differ in one place. Keep 304 of the 448 edges and forbid a complete square. Can every such graph be turned into an entry in Minamoto's list by permuting coordinates and flipping bits?

**No.** The graph below has a property absent from every one of the 19,866 entries. This answers the coverage part of [Minamoto's Open Problem 3, p. 50](https://arxiv.org/pdf/2603.29127v5#page=50). The paper explicitly left coverage open. Its count of 180 classes *within the catalogue* stands.

The accompanying enumeration gives **at least 1,416 classes**, containing **at least 262,019,520 labelled graphs**. The exact total remains open. The maximum edge count 304 is due to [Zhou, Ma, Yang, Ren, Yang and Li](https://arxiv.org/pdf/2611.27284v3#page=2). The comparison below only needs the graph sizes, independently of that upper bound.

## The proof in one comparison

Write the vertices as integers from 0 to 127, and let S(x) be the set of active bit positions at x. Count unordered antipodal pairs with equal sets,

    A(G) = #{0 ≤ x < 64 such that S(x) = S(127 − x)}.

Flipping any bits commutes with taking the antipode. A coordinate permutation also commutes with it and relabels every set S by the same permutation. These transformations exhaust cube automorphisms. Indeed, after a translation fixes zero and a permutation fixes its seven neighbours, every vertex is determined by its distances to those eight points. Thus A is an invariant under exactly the equivalence relation in the question.

Here is a counterexample in seven hexadecimal words, in direction order 0 through 6.

    ee7ee7ee77877877   77e77e77ee1ee1ee   bbdbbdbbdd2dd2dd
    69e7e79696ffff69   e79669e7ff6996ff   96e7e76969ffff96
    e7e718e7e718e7e7

For direction j, list the 64 integers x with bit j clear, in increasing order. Bit k of word j, counted from the right starting at zero, selects edge {x, x+2^j} for the kth integer. The words contain 304 ones. To check a square in directions a,b, ask whether x and the opposite corner obtained by flipping a and b both have a and b active. This never happens. Every four-cycle in a cube is such a square because each changed bit must change an even number of times.

The executable certificate [Antipodes.py](Antipodes.py) verifies these statements, and finds A = 0. An independent scan of the complete published data yields the following exact frequencies.

| A | 0 | 1 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Catalogue | 0 | 2164 | 104 | 229 | 233 | 376 | 1118 | 1082 | 953 | 2677 | 4183 | 3958 | 1965 | 731 | 93 |

All other counts vanish. Since no catalogue entry has A = 0, no symmetry takes the displayed graph to a catalogue entry. **This completes the finite counterexample.** For a shorter replay, the same test on the published 180 orbit representatives suffices. The full scan avoids relying on the published orbit reduction. The [Lean comparison](Compare.lean) separately checks all 180 representative inputs. It proves that a map respecting opposite vertices and a common relabelling of incident directions cannot take any of them to the example.

## How far the gap extends

[Four switches](Four-switches.md) classifies all 3,072 graphs for one fixed set of 40 bridges. Testing all cube transformations puts this family in 72 classes. Only one class occurs among the published 180. We then allowed local reassignments around one or two vertices. Starting from this union of 251 classes, the moves reached [1,112 classes](neighbors.csv). Changes in three directions added 281. An exhaustive search at the two smallest possible direction counts added 15. A final search added eight more. The [full certificate](master.csv) and [census argument](Census.md) describe this larger set. The search is a way of finding witnesses. No assumption that the moves connect all maxima is needed.

The check in [verify.cpp](verify.cpp) uses [orbits.cpp](orbits.cpp) for the elementary graph operations. It reads each graph directly, checks 608 reciprocal incidences and rejects any two distinct vertices with two common neighbours. It forms the lexicographically least list of incident-direction masks over all 7! · 128 = 645,120 cube transformations. The 1,416 minima are distinct. Exactly 441 have A = 0. The number of transformations attaining each minimum is the stabilizer size s, so the labelled count is the sum of 645,120/s. The original 180 classes are included, leaving at least **1,236 additional classes** and **227,792,320 additional labelled graphs**.

The published catalogue is [Minamo Minamoto's data release](https://github.com/minamominamoto/c4free-hypercube/tree/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b). The comparison fixes that revision. It makes no claim about all other collections or global priority. See [replay instructions](README.md) for hashes, encodings and the exact scope of the Lean check.

## Origin and limits

Gregory Fairweather proposed comparing mirrors, folding a cube into layers and asking what the resulting measurements forget. Here that question becomes an exact test of incident directions at opposite vertices, followed by a classification of the choices hidden by one fixed set of bridges. The explicit constructions, calculations and written deductions were developed with AI assistance. Minamoto supplied the catalogue and question. Zhou and coauthors supplied extremal bounds and counting tools. The work concerns a finite classification question. It leaves the full orbit count, the universal degree question and the asymptotic Erdős hypercube problem separate.
