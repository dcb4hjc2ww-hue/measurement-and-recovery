# Every time through a quarter of the cube

Gregory Fairweather · Regis University  
28 December 2026 · Research draft for independent review · Developed with AI assistance

**Result.** For each integer $d\ge 2$ and each $1\le T\le 2^{d-2}$ there is a minimum zero forcing set of the binary cube $Q_d$ with first simultaneous completion time exactly $T$. Starting from a whole blue facet, make $T-1$ specified exchanges. The reflected Gray order and a choice of two slots prevent shortcuts. No search is needed.

[Four-page proof](Hypercube-Interval.pdf) · [Text version](INTERVAL.md) · [Lean theorem](Interval.lean) · [Build and kernel log](LEAN.txt)

## Which problem this answers

Brimkov, Cameron and Grubbs, [*On the forts and related parameters of the hypercube graph*, Section 6](https://arxiv.org/pdf/2507.10826#page=17), ask for every integer time in this range. We use their standard rule on [page 4](https://arxiv.org/pdf/2507.10826#page=4). All legal forces act in the same round with the previous round's colors.

There is a stronger interpretation of “full interval.” Let $I_d$ contain all times of minimum successful starts and $P_d=\max I_d$. We prove $[1,2^{d-2}]\cap\mathbb Z\subseteq I_d$. We do **not** prove $I_d=[1,P_d]\cap\mathbb Z$. The proposed equality $P_d=2^{d-2}$ in [Conjecture 4.4](https://arxiv.org/pdf/2507.10826#page=12) fails already for $d=6$, as [JunHong Ong's 17-round example](https://github.com/junhong128/hypercube-propagation-time-conjecture-counterexample/blob/c1cd253f293f36857608be0c99e59220dcc93e05/derivation.md) shows. The interval result requires no upper bound on $P_d$.

## Check the statement first

Read **Quarter.fullInterval** at the end of [Interval.lean](Interval.lean). Its only parameters are the dimension and time and their range conditions. Its existential witness is a predicate on all binary words of length $d$. The four conjuncts say that the initial set has half the vertices, every vertex is blue at $T$, no earlier round is complete, and every successful start is at least as large. Neither a Gray walk nor a forcing schedule is supplied as a hypothesis.

| Files | Role |
|---|---|
| [Timing](Timing.lean), [PathClock](PathClock.lean) | Simultaneous update, one-bit adjacency, layered coordinates and first completion |
| [Minimum](Minimum.lean) | Lower bound for all starts via binary row equations |
| [GrayOrder](GrayOrder.lean) | Recursive Gray order and the two identities for edges that skip indices |
| [GrayClock](GrayClock.lean) | Construct the start and prove completion by the requested round |
| [GrayGuard](GrayGuard.lean) | Prove the three conditions preventing earlier completion |
| [GraySize](GraySize.lean) | Prove the size and construct an order for every required dimension |
| [Interval](Interval.lean) | Transport edges, rounds and cardinalities back to ordinary bit strings |

## Reproduce

Use Lean 4.33.1. The toolchain and mathlib commit are pinned. With elan, Git and network access, run from this folder.

```sh
lake update
lake build
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Interval -v
```

The recorded local test built the eight modules from source in a clean output directory using the same revision of mathlib from an existing cache. It then ran the fresh checker. The only reported axioms of the final theorem are propext, Classical.choice and Quot.sound. See [LEAN.txt](LEAN.txt). No computational table is an input to the theorem.

## Run the examples separately

Use Python 3.10 or later and a C++17 compiler. No Python packages are required. Keep assertions enabled. The first command generates the four-round example. Bit $4g(i)+2\ell+s$ of the mask is one when that vertex starts blue. Here $\ell$ is the layer and $s$ is the slot.

```sh
python3 -B interval.py 4 4
python3 -B clauses.py
python3 -B interval.py --all 14 > gray.csv
c++ -std=c++17 -O3 replay.cpp -o replay
./replay gray.csv
python3 -B test_replay.py
python3 -B exchanges.py
```

- [clauses.py](clauses.py) compares the recursive order with the direct formulas and checks the three conditions for 175,274 round boundaries in 1,023 starts through dimension 11. [Results](CLAUSES.txt)
- [replay.cpp](replay.cpp) reads the generated starts, simulates all legal updates, and checks each arrival time again by minimizing over adjacent sources. It checks 8,191 dimension–time pairs through dimension 14, one construction per pair. The CSV must cover exactly that range. [Results](REPLAY.txt)
- [test_replay.py](test_replay.py) requires the C++ program to reject four bad inputs, including a valid one-round start labeled four rounds. [Negative controls](CONTROLS.txt)
- [exchanges.py](exchanges.py) checks that no vertex participates twice in one dimension's sequence of exchanges. [Results](EXCHANGES.txt)

### One exchange per additional round

A written corollary of the construction is that the starts form a shortest path in the graph of minimum zero forcing sets where an edge replaces one vertex by another. For $T<U$, the removed vertices have distinct Gray indices $T,\ldots,U-1$ in layer A. The added vertices have distinct indices $T-1,\ldots,U-2$ in layer B. The layers are disjoint, so $|S_T\mathbin{\triangle}S_U|=2(U-T)$. Any sequence between these two starts needs at least $U-T$ exchanges, and our sequence uses exactly that many. Every intermediate start has the prescribed first completion time. This distance observation is a consequence on paper. The Lean declaration formalizes existence, size and timing for each target.

To verify the distributed files before running, use `shasum -a 256 -c SHA256SUMS`.

## Credit and status

The question belongs to Boris Brimkov, Thomas R. Cameron and Owen Grubbs. The cube zero forcing number was known previously. The Gray order and the paperfolding sequence are classical. Gregory Fairweather proposed using mirrors, folding and the interaction between layers. The proposed contribution is the construction pairing these ingredients with a proof that every legal parallel update respects the desired first completion time. The proof, code and formalization were developed with AI assistance. Independent scholarly review and priority assessment remain outstanding.

