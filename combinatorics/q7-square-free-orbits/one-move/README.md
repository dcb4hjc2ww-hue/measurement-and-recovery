# One move beyond the seven-cube catalogue

Gregory Fairweather · Regis University · 28 December 2026  
Research note and reproducible certificates for independent review

**A single exchange at one vertex takes a known example outside the 180 published classes.** Repeating such exchanges reaches exactly **735 classes** from those 180. A separate check certifies **at least 1,422** classes in all. Each of the six additions to our [earlier 1,416](../Census.md) is isolated under this rule.

## A counterexample you can check first

The seven-cube has 128 vertices labelled by seven-bit strings. Each of its 448 edges flips one bit. We seek graphs with no four-cycle. [Zhou et al., Theorem 1.1](https://arxiv.org/pdf/2611.27284v3#page=2) give the extremal value of 304 edges. [Minamo Minamoto, Open Problem 3](https://arxiv.org/pdf/2603.29127v5#page=50) asks whether the 180 symmetry classes in a sample of 19,866 examples cover all optima and asks for the total number of classes. A cube symmetry permutes coordinates and may flip any subset of them.

Start with [representative 123](data/reps.csv) in zero-based order, the 124th data row. At vertex 125 make the following exchange.

| Keep the edge to | Remove the edges to | Add the edges to |
|---|---|---|
| 121 | 124, 127, 117 | 109, 93, 61 |

Record the retained coordinate directions at each vertex. Count opposite pairs with identical records. Any cube symmetry preserves opposites and applies the same permutation to both records, so this count is invariant.

Every representative has a matching pair. The starting graph has just one, at 10 and 117. After the exchange, no pair matches. The changed graph still has 304 edges and contains no square. **It therefore belongs to a class absent from the sample.** This answers the coverage part of the question. The exact total is not established here.

[OneMove.lean](OneMove.lean) checks the starting row, exchange, edge counts, coordinate squares and opposite pairs. Its theorem `Coverage.missing` excludes every map from a listed representative that preserves opposite vertices and applies a common function to their direction records. The preceding observation puts every cube symmetry in this family. [OneMove.py](OneMove.py) checks all 180 records against [Inputs.lean](Inputs.lean) and tests square-freeness by common neighbors. The extremal bound and identification of the published data are external inputs.

## How far can one-vertex exchanges go?

At any vertex replace a nonempty subset of its incident edges with equally many absent edges there. Each resulting graph must stay square-free. Allow any cube symmetry between steps. We enumerate all exchange sizes, starting with one representative of each verified class.

| Component, named by its first row | Starting classes | Classes reached |
|---|---:|---:|
| 2 | 177 | 466 |
| 27 | 3 | 269 |
| Remaining 37 components | 0 | 0 |
| **Total** | **180** | **735** |

Of the 11,847 legal changes, every one removes three edges and adds three. After identifying parallel links and reversing moves, there are 4,757 undirected links. The components consist of 33 singletons and six larger groups of sizes 10, 10, 269, 269, 365 and 466. The farthest reachable classes require eight steps. To reach every listed class requires exactly 37 more starting classes, one in each missed component. See the [distances, predecessors and possible starts](paths/reachability.csv).

**Why an unlisted graph cannot provide a shortcut.** At a vertex x test every neighbor set of the required size. Two proposed neighbors are incompatible exactly when they have a common neighbor other than x. This tests every square that could change. For every legal choice we exhibit a checked cube symmetry to a row of the list. Relabelling carries a legal exchange to a legal exchange. By induction, a path starting in either reached component stays there, even if more classes exist elsewhere. Conversely the predecessor records give paths to all 735. Distances change by at most one along any link. These facts certify both the reachability count and the shortest distances.

## Checking the lower bound

For each [graph](data/Q7.txt) count eight-step closed walks at each vertex and sort the 128 counts. An isomorphism preserves this list. To compute a count at x, square the number of four-step walks from x to each possible midpoint, then sum over midpoints. This pairs the first half of a walk with the reverse of its second half. All 1,422 lists are distinct. Each graph passes its own edge and square checks.

[Explicit relabellings](data/previous.csv) match every row of [the earlier dataset](../master.csv) to a different row here. The six remaining rows are **1224, 1228, 1328, 1329, 1330 and 1403**. No legal one-vertex exchange leaves any of them. Thus a search confined to this rule cannot recover those six from the earlier dataset. This finite result leaves the asymptotic [Erdős problem 86](https://www.erdosproblems.com/86) open.

## Reproduce the results

Keep the parent directory and its `master.csv`. Run the following here with Python 3.11 or later, assertions enabled, and Lean 4.33.1 with leanchecker. Python uses only the standard library.

```bash
python3 -B OneMove.py  # small counterexample alone
bash check.sh          # Lean and kernel replay of the small example
bash replay.sh         # all Python checks, including the small example
```

To retain the generated move table and paths, use `bash replay.sh my-run` with a new directory name. [Certificate.py](Certificate.py) checks separation and the earlier list. [Routes.py](Routes.py) enumerates removed and inserted edges. [Replay.py](Replay.py) independently enumerates full neighbor sets, checks the relabellings of all moves and [all reference entries](data/reference.csv), and reconstructs the path table. The larger counting and reachability arguments use computation outside Lean. [Lean output](lean.txt) · [Python output](replay.txt).

Each 112-digit hexadecimal graph starts at its most significant bit. Directions run from bit 0 to bit 6, then smaller endpoints increase within each direction. Rows and move numbers are one-based, excluding headers, except for the zero-based index in `reps.csv`. The digit at position j of a permutation gives the new position of bit j, counting from zero. Apply the permutation before XOR with the flip mask. In the local labelling the displayed exchange is move 5155 at vertex 115, from row 501 to row 194.

## Credit and scope

Minamo Minamoto supplied the [reference catalogue and witnesses](https://github.com/minamominamoto/c4free-hypercube/tree/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b) under the [MIT license](data/UPSTREAM-LICENSE.txt). The [earlier reproduction instructions](../README.md#reproduction) connect those representatives to the sample. Gregory Fairweather proposed comparing opposite vertices and exploring changes and paths. AI assistance contributed the construction, mathematical formulation, software, checks and drafting. This research note makes no claim of peer review, historical priority or institutional endorsement.
