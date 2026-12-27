# Where a degree exception would have to hide

[Minamoto's fourth question](https://arxiv.org/pdf/2603.29127v5#page=50) asks if the degree list must be 32 fours and 96 fives for a locally maximal square-free seven-cube with 304 edges. The known upper bound makes every such graph locally maximal. **We have restrictions on a counterexample. The general question remains open.**

## A test by counting squares

Let E count squares with no edges and O count squares with exactly two opposite edges. Count adjacent edge pairs on each square. For zero, one, two adjacent, two opposite and three edges, the number of adjacent pairs minus the edge count plus one is respectively 1, 0, 0, −1 and 0. Every adjacent pair belongs to exactly one square, each edge to six, and there are 672 squares. Thus

    E − O = Σᵥ binom(dᵥ,2) − 6·304 + 672
          = Σᵥ (dᵥ−4)(dᵥ−5)/2.

The last equality uses 128 vertices and 608 incidences. Each summand is a nonnegative integer. Equality E = O is equivalent to the requested degree list, by summing degrees. This is a specialization of the counting approach of [Zhou et al., Lemma 2.4](https://arxiv.org/pdf/2611.27284v3#page=4). All 1,416 representatives in the present list have E = O = 0. Any counterexample needs E > O and minimum direction count at least 42 by [the census](Census.md).

## A restriction on either parity class

Adapt the three-star argument in [Zhou et al., Section 3](https://arxiv.org/pdf/2611.27284v3#page=4) to **304** edges. The paper's contradiction argument there starts with 305. Fix one parity P of the 64+64 bipartition. Each of the 560 three-faces can contain at most one full three-star centered on P. Two possible centers differ in two bits, and their two stars would complete a square. Call the number of faces without such a star h. Then

    h = 560 − Σ_{v in P} binom(dᵥ,3) = 16 − Σ_{v in P} q(dᵥ),
    q(d) = binom(d,3) − 6d + 20.

The costs q(0),…,q(7) are 20,14,8,3,0,0,4,13. In particular degree 0 is impossible. Write a₁, a₂, b, c, u for the numbers of degrees 1, 2, 3, 6, 7 in P.

Each of the fourteen six-faces F has a corresponding count h(F) between 0 and h. Each missing three-star contributes to four six-faces. In F let k count vertices of P with local degree at most two and z count vertices with local degree six. There are 160 three-faces and 32 vertices of P in F. Reducing the local binomial sum modulo 3 gives

    h(F) ≡ 2 + k − z   (mod 3),     h(F) ≥ 2 − 2k − z.

For k ≥ 1 the inequality follows by nonnegativity. For k = 0 it follows from the residue when z ≤ 1 and is immediate otherwise. Summing over F gives

    4h ≥ 28 − 14(a₁+a₂) − 6b − c − 7u,
    42a₁ + 18a₂ + 6b + 15c + 45u ≤ 36.

In particular there are no degrees 1 or 7. We get 6a₂ + 2b + 5c ≤ 12. If a₂ = 2 then b = c = h = 0. Every six-face must then contain exactly one of the two exceptional vertices by the residue formula. This forces them to be antipodes, impossible within one parity in odd dimension. So a₂ ≤ 1.

If b = 5 then a₂ = c = 0 and h = 1. Since h(F) ≤ 1, each F must have k ≥ 1. There are 15 incidences with k in all, so thirteen faces have k = 1 and one has k = 2. Their h(F) values sum to 1 by the residue formula, contradicting 4h = 4. Larger b already exceeds the cost budget. Hence b ≤ 4 and c ≤ 2 on each side.

## If there is exactly one empty square

Assume the degree list fails and E = 1. Then O = 0 and exactly one vertex has degree three or six. An empty square S has five perpendicular directions. Along each such direction the four edges leaving S cannot all be present. The parallel square has a missing edge, which would otherwise have two opposite selected sides on the connecting square and both other sides absent.

The corners of S therefore have degree sum at most 20 − 5 = 15. The unique exception must be a degree-three corner x. The other corners have degree four, and exactly three edges leave S in each perpendicular direction.

This produces two further computational tests, using [Facets.py](Facets.py) and the exhaustive small lists in [Census.md](Census.md).

1. Every six-face containing S has at most 130 edges. None of the 12,236 six-cube classes with 131 or 132 edges has more empty than opposite-only squares. Every six-face containing S would inherit E = 1 and O = 0.
2. Every five-face containing S has at most 54 edges by the corresponding 55- and 56-edge lists. Among 39,747 classes with 54 edges only eleven have E = 1 and O = 0. Their empty-square corner degrees are (2,2,2,2) in six classes and (2,2,2,3) in five. In our configuration any five-face containing S retains three perpendicular directions with three outgoing edges apiece. Thus the corner sum is nine and only the second profile could work. In particular, fixing any two of the three perpendicular directions used at x leaves local degree one there. Each of those three five-faces has **at most 53 edges**.

These are necessary conditions. They exclude some starting configurations for a future exhaustive search. They do not exclude a sole empty square or handle all configurations with multiple empty squares.
