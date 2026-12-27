# Which parts of the seven-cube census are complete?

Work with spanning subgraphs of the binary cube, retaining isolated vertices. A square is a two-dimensional face. Equivalence always means a cube symmetry. Write t for the smallest of the seven direction counts. All results in this note are computer-assisted. They use exact integer operations and assume the published extremal bounds for dimensions 4 through 7 in [Zhou et al., Table 1](https://arxiv.org/pdf/2611.27284v3#page=2).

## Census at 304 edges

| t | Distinct classes | Labelled graphs | Classes without a matching antipodal pair | Scope |
|---:|---:|---:|---:|---|
| 40 | 282 | 36,227,520 | 122 | Complete under the enumeration below |
| 41 | 461 | 97,735,680 | 138 | Complete under the enumeration below |
| 42 | 654 | 124,830,720 | 177 | Lower bound |
| 43 | 19 | 3,225,600 | 4 | Lower bound |
| All | **1,416** | **262,019,520** | **441** | Lower bound |

Deleting a direction leaves two six-cubes with at most 132 edges each. Thus t ≥ 304 − 264 = 40. Averaging gives t ≤ 43. The first two rows together account for exactly 743 classes and 133,963,200 labelled graphs. The lower bound across all rows can be checked from [master.csv](master.csv) without trusting completeness, the search strategy or any extremal bound.

## A recursive enumeration

Split along a least-used direction. The two layers have edge sets H and K on the same smaller cube. A proposed set of crossing positions B works exactly when it is independent in the common-edge graph H ∩ K. Indeed every square meeting both layers uses a common edge and has crossings at both ends. This is the only additional condition once both layers avoid squares.

Choose the larger layer up to symmetry. Try the other layer in all relative orientations, since simultaneously changing both layers is a symmetry of the whole cube. Equal-size layers can be exchanged. Ties between directions can duplicate solutions and are harmless. Reject an orientation if any other direction count is smaller than the required crossing count.

* **Four dimensions.** In vertex order, assign every subset of forward edges and reject already completed squares and branches unable to reach 20 edges. At edge counts 20 through 24 the labelled counts are 1,553,936, 158,144, 7,552, 192 and 8. Only the larger layer needs to be reduced to representatives.
* **Five dimensions.** For e = 54, 55, 56, the layers together contain at least e − floor(e/5) ≥ 44 edges. Each has at most 24. The larger therefore has at least 22 and the smaller at least 20. [Small.cpp](Small.cpp) enumerates every independent set of the required size by branching on a vertex of the common graph, either excluding it or retaining it and excluding all its neighbours.
* **Six dimensions.** For e = 131, 132 the internal sum is at least 110. Each layer has at most 56. The possible sizes are 56+56, 56+55, 56+54 and 55+55. [Six.cpp](Six.cpp) enumerates these cases. A matching of size r forbids more than 32 − r crossing positions, so a greedy matching already rejects many pairs. Surviving cases receive an exact matching bound and an exact-size independent-set search. This stage permits nonmaximum independent sets.
* **Seven dimensions.** When t = 40 only 132+132 is possible. When t = 41 only 132+131 is possible up to exchange. [Seven.cpp](Seven.cpp) tries the 720 permutations and 64 translations of the second layer with the same direction test. A greedy matching in either order is a sound rejection test. The remaining graph is bipartite by parity. Augmenting paths find a maximum matching. By Kőnig's theorem its size r gives an independence number of 64 − r. Values below t fail. Values above t would contradict the **independently established 304 bound**, since keeping more crossings would give a larger square-free graph. The code asserts equality on every survivor. Hence every uncovered vertex must be selected, and exactly one endpoint of each matched edge must be selected. Branch on undecided edges, propagating forced choices. This use of the extremal bound prevents reading this enumeration as an independent proof of that same bound.

[AuditSmall.cpp](AuditSmall.cpp) rechecks the smaller outputs by all cube symmetries and direct validity tests. These checks detect repeats and invalid candidates. The exhaustive generation argument above is needed to exclude omissions.

| Dimension | Edges | Classes | Labelled graphs |
|---:|---:|---:|---:|
| 5 | 56 | 11 | 10,160 |
| 5 | 55 | 546 | 1,908,352 |
| 5 | 54 | 39,747 | 150,437,760 |
| 6 | 132 | 122 | 3,375,360 |
| 6 | 131 | 12,114 | 543,928,320 |

| t | Relative placements after direction filter | Exact matching calls | Feasible placements | Completions before symmetry reduction |
|---:|---:|---:|---:|---:|
| 40 | 345,738,240 | 638,236 | 3,268 | 3,268 |
| 41 | 61,281,656,832 | 2,239,081 | 3,500 | 3,500 |

A placement counts orientations with multiplicity. [Bridges.cpp](Bridges.cpp) rechecked every marked minimum direction of the representatives, testing whether any missing crossing can be forced. None could. These 344 and 543 choices of a minimum axis give respectively 23 and 13 different crossing sets up to six-cube symmetry. Fixing both layers determines the crossings here. In the reverse direction, one fixed set of crossings admits [3,072 different choices of the layers](Four-switches.md).

## Further tests at 42 and 43

At t = 42 the split is 132+130 or 131+131. At t = 43 it is 132+129 or 131+130. There is a useful exclusion in the balanced case at 42. Of the 131-edge classes, 9,588 have zero empty squares, 2,443 have one and 83 have two. For layers with at least two empty squares in total, [Holes.cpp](Holes.cpp) ran the same exact test.

| Empty squares inside the two layers | Placements after direction filter | Feasible |
|---|---:|---:|
| 2 + 2 | 63,561,216 | 0 |
| 2 + 1 | 4,243,282,944 | 0 |
| 2 + 0 | 16,974,972,672 | 0 |
| 1 + 1 | 71,798,968,320 | 0 |

This rules out all four cases across **93,080,785,152** placements, leaving 0+0 and 1+0 for the [subsequent full balanced search](Balanced.md). That search covers 433 classes. Any missing classes at 42 admit only 132+130 least splits. Squares using the splitting direction are outside this count.

## How much can a local change hide?

Freeze all edges outside a chosen group of directions and require 304 edges in the completed graph. Each of the 1,416 representatives gave a unique completion for all 9,912 one-direction and 29,736 two-direction choices. With three directions, 45,151 choices had one completion, 1,394 had two, and 3,015 had four. This accounts for all 49,560 groups. All completions returned to the known classes. These statements apply to the listed representatives and hence their symmetry images.

For three directions write the cube as eight four-cubes indexed by the three-cube. Each of the twelve outer edges gets a set of crossing positions independent in its two layers' intersection. For each outer square the four corresponding sets must have empty intersection. Those two tests cover all unfrozen square types. [Blocks.cpp](Blocks.cpp) bounds the total by the sum of individual optima, splits a conflict by the first edge to omit its position, then enumerates tied optimal choices once a compatible optimum is reached. At that point the 304 bound forces equality. The replay reported zero skipped groups. Local closure alone gives no reason to suppose all classes are reachable.

See [the degree constraint](Degrees.md) and [replay instructions](README.md).
