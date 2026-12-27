# Four switches at the poles

Gregory Fairweather · Regis University  
Mathematical research draft · 27 December 2026

**Theorem.** In the seven-cube split along bit 6, prescribe precisely the 40 crossing edges whose lower ends form the mask `e7e718e7e718e7e7` (bit 0 is vertex 0). Exactly **3,072** labelled square-free graphs with 304 edges have these crossings. There are 192 possible first halves. Every first half has exactly 16 partners.

This is a classification for one specified set of bridges. No symmetry assumption on the two unknown halves is required.

## Coordinates

Write each half as a product of two three-cubes, with vertex number x + 8y. In each factor take a pair of opposite poles. The other six vertices form a cyclic rim. The rim vertex with index i joins pole i mod 2 by a spoke. Use the following cyclic orders and pole orders, all indexed from 0.

| Factor | Rim | Poles |
|---|---|---|
| x | 0, 1, 5, 7, 6, 2 | 4, 3 |
| y | 0, 1, 3, 7, 6, 4 | 2, 5 |

M denotes the 36 points with two rim coordinates, R the 24 with one pole, and P the four with two poles. The prescribed crossing set is M together with P. The only edges induced within this set are the 72 rim edges inside M. No such edge can occur in both halves, since the two bridges would complete a square.

## A sharp count

The halves have 264 edges together. Each has exactly 132 by the known [six-cube maximum](https://arxiv.org/pdf/2611.27284v3#page=2). In one half let m, r, p be the numbers of present edges inside M, inside R and from P to R, respectively. Let s count **missing** spokes from M to R. Thus

    132 = m + r + p + 72 − s.

Each retained M edge determines a square by taking the spoke in the other coordinate. A missing R rim edge can block three such squares and a missing M–R spoke at most two. The 36 products of two spokes must also be blocked. A missing P–R edge blocks three and a missing M–R spoke blocks one. Therefore

    m  ≤ 3(24 − r) + 2s,
    36 ≤ 3(24 − p) + s.

Adding gives 3 · 132 ≤ 324 + 2m, so m ≥ 36. The two halves have disjoint M edges, so both attain 36. **Every inequality is tight.** In particular r + p = 24 + s, every product of spokes has exactly one missing edge, and each missing M–R spoke forces both perpendicular rim edges at its M endpoint to be present.

## Why the middle cannot lose a spoke

At each pole pair, one group of three outgoing spokes must be complete. Otherwise two omitted spokes in different groups would double-cover a product square. If the other group has k retained spokes, exactly 3k M–R spokes are missing in the corresponding 3 by 3 block of rim indices. These blocks are indexed by the two parities (i mod 2, j mod 2).

Suppose an x spoke is missing at (i,j). Both y rim edges there are present. The two adjacent y rim vertices j−1 and j+1 join the same y pole. One of those y spokes must be absent or we get a square. This changes the second parity. Repeating in x changes the first parity, then y changes the second again. Independently of the signs of the steps, all four parity blocks now contain an omission. The argument starting in y just interchanges x and y.

Consequently s ≥ 12. The four three-cubes obtained by fixing one coordinate at a pole partition the r + p edges. Each has at most nine edges, since its six squares each need a deletion and an edge hits only two. Hence 24 + s ≤ 36. Equality forces k = 1 at each pole pair and all four three-cubes to have nine edges. But in a nine-edge three-cube the three deleted edges cannot meet, since any two incident edges share a square. Its minimum degree is at least two. The group with k = 1 gives degree one at its pole in that slice, a contradiction. Thus **s = 0**.

## Count without guessing

Each pole pair now retains one complete group and omits the other. This gives four independent binary switches in each half.

All 72 M–R spokes are present. Two consecutive retained rim edges in a slice would close a square through the common pole of their far ends. Thus each of the 12 six-cycles in M contains at most three retained edges. Their total is 36, forcing an alternating matching on each. Equality in the first counting inequality says that every missing R rim edge faces three retained M edges, and every present R rim edge faces none. So the three parallel M matchings at levels of a common parity agree. The R matching is their complement.

Four bits remain in the first half. The pair h₀,h₁ specifies the starting parity of the horizontal edges selected at even and odd y levels. The pair v₀,v₁ does the same vertically according to x parity. The second half must complement all four bits. A square made of two rim directions occurs precisely when h₀ = h₁ and v₀ = v₁. Indeed both opposite edges in each direction require the same choice on adjacent levels. If both choices are constant, the selected horizontal and vertical edges give such a square. Hence 16 − 4 = 12 patterns survive.

Conversely these choices break every square. Within a factor, each square uses two consecutive rim edges. Between factors, the rim–rim squares are excluded as above, the rim–spoke squares have complementary rim choices, and the spoke–spoke squares each lack a pole edge. Between halves, the M matchings are disjoint. The construction has 132 edges per half. Its choices are recoverable from its labelled edges. This proves the count

    12 · 16 · 16 = 3,072.

## A check on what the construction adds

Let a count the pole pairs choosing x, over the eight pairs in both halves. In a three-cube an alternating rim matching contains one edge of each direction, and the three spokes at a pole also contain one of each. Each half contributes eight rim edges and twelve M–R spokes per direction, before the pole choices. Thus the seven direction counts are

    (40+a, 40+a, 40+a, 48−a, 48−a, 48−a, 40).

For any three directions, all sixteen parallel three-cubes can have nine edges only if those directions sum to 144, which also suffices. This requires a = 0 or 8. Just 24 of the 3,072 graphs have such a triple. The other 3,048 escape this restriction.

[The generator](both.py) tests all 4,096 words directly on all 672 squares. A separate [incidence check](four.py) reconstructs the 16 completions for one specified half. The proof above establishes exhaustiveness for arbitrary halves under the stated bridge hypothesis. The separate [coverage result](Coverage.md) only needs one of the graphs.
