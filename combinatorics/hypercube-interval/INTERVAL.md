# Every time through a quarter of the cube

**Gregory Fairweather · Regis University**  
Research draft for independent review · 28 December 2026 · Developed with AI assistance

In the binary cube $Q_d$, two vertices are adjacent when their strings differ in exactly one bit. At each round, every blue vertex with exactly one white neighbor colors that neighbor blue. All decisions use the colors at the start of the round. A zero forcing set is a choice of initially blue vertices that eventually colors the entire cube.

> **Theorem.** For every $d \ge 2$ and every integer $1 \le T \le 2^{d-2}$, there exists a zero forcing set of size $2^{d-1}$ in $Q_d$ whose first completion time is exactly $T$. No smaller set succeeds.

This answers the interval question in [Brimkov, Cameron and Grubbs, Section 6](https://arxiv.org/pdf/2507.10826#page=17). The difficulty is to prevent early completion even when every available force acts immediately. A reflected Gray order lets two extra bits do that work.

### The construction

Put $m=d-2$, $n=2^m$ and $k=T-1$. Order the vertices of $Q_m$ by the Gray word $g(i)$, the bitwise exclusive OR of $i$ and its right shift by one, for $0 \le i < n$. For positive $i$, remove all factors of two. Set $c_i=0$ if the remaining odd part is 1 modulo 4, and $c_i=1$ if it is 3 modulo 4.

Use the last two bits to specify a layer and a slot. Write $A_i(s)=(g(i),0,s)$ and $B_i(s)=(g(i),1,s)$ for $s=0,1$. The following two rules specify the entire start.

- **Layer A.** Start every vertex blue except $A_i(c_i)$ for $1 \le i \le k$.
- **Layer B.** Start every vertex white except $B_{i-1}(c_i)$ for $1 \le i \le k$.

Each extra round requested exchanges one blue vertex for one white vertex. The number of blue vertices stays at $2n=2^{d-1}$. For $k=0$ the blue facet finishes in one round. Assume $k \ge 1$ below.

### Four rounds on four bits

For $d=T=4$ the Gray words are 00, 01, 11, 10. The three slot bits are 0, 0, 1. Number vertices by reading their four bits as binary integers. The table shows every new blue vertex.

| Round | Newly blue vertices | Total blue |
|---|---|---|
| 0 | 0, 1, 2, 5, 6, 8, 13, 15 | 8 |
| 1 | 4 | 9 |
| 2 | 7, 12 | 11 |
| 3 | 3, 9, 14 | 14 |
| 4 | 10, 11 | 16 |


## Why the clock advances

### Two rules for the extra edges

Write $i \sim j$ if the Gray words $g(i)$ and $g(j)$ are adjacent. Consecutive indices are adjacent. We also need to control every edge that skips past the next index. For $i \sim j$ with $j>i+1$, the following hold.

> **Opposite slots.** $c_j=1-c_{i+1}$.  
> **Reflection.** $i+1 \sim j-1$.

To invert the Gray map, recover each binary bit by summing the Gray bits at its position and higher, modulo two. Flipping a Gray bit therefore complements a nonempty suffix of the binary address. Conversely, complementing a suffix flips one Gray bit. Binary increment complements such a suffix, which proves consecutive adjacency.

If the suffix has length $p$, the indices $i,j$ are reflections in the same aligned block of $2^p$ consecutive integers. Moving both one step inwards preserves this reflection, proving the second rule. Also $i+1+j$ is divisible by $2^p$. Since $i+1$ is strictly between the start and the midpoint of the block, the largest power of two dividing $i+1$ is at most $2^{p-2}$. Divide $i+1+j$ by that power of two. The quotient is divisible by four. The odd parts of $i+1$ and $j$ are therefore negatives modulo four. This proves the first rule.

### Completion by round T

Suppose both A slots through index $i$ are blue by round $i$, initially true for $i=0$. For $0 \le i < k$ the intended force in round $i+1$ goes from $A_i(c_{i+1})$ to $A_{i+1}(c_{i+1})$.

The matching B slot at the source started blue. Any adjacent index $j>i+1$ up to $k$ has its A vacancy in the opposite slot. All A vertices past $k$ started blue. Thus if the target is still white, it is the unique white neighbor. This proves the induction. At round $k$ all of A is blue. In round $k+1$ each remaining white B vertex can be forced by its A copy.

### Three conditions that prevent early completion

Let $b_i=1-c_{i+1}$ for $0 \le i < k$. We claim that after each round $0 \le t \le k$, the following vertices are white. Other white vertices are allowed.

- **I.** $A_i(c_i)$ for $t < i \le k$.
- **II.** $B_i(b_i)$ for $t \le i < k$, and both slots of $B_k$.
- **III.** $B_v(c_i)$ whenever $v$ is outside $[t,k]$, $v \sim i$ and $t < i \le k$.

Condition III keeps track of vertices outside the current interval. Those vertices could otherwise start a shortcut back into the interval. All three conditions hold at time zero.


## Why the clock cannot run fast

Assume I, II and III at $t < k$. A potential source is **blocked** if it is white or has a white neighbor other than the target. A white slot blocks both slots at that layer and index when the target is elsewhere. We use two consequences of the conditions.

- **Coverage.** Every index in $[t,k]$, or adjacent to an index in $(t,k]$, has a white B slot, by II and III.
- **Boundary.** If $v \le t$ and $v \sim i$ with $t+2 \le i \le k$, then $B_v(c_i)$ is white. For $v<t$ use III. For $v=t$ use the opposite-slots rule and II.

### I. A vacancies at the next round

Fix $t+2 \le i \le k$. The target $A_i(c_i)$ is white. Its B copy is blocked by II. The opposite A slot sees a white B copy or the white $A_{i+1}(c_{i+1})$, since $b_i$ and $c_{i+1}$ are opposite when $i<k$. At $i=k$ both B slots are white. A potential source at a neighboring A index $v$ is blocked by I when $t<v \le k$. Otherwise its B copy is white by III or the boundary observation.

### II. B vacancies at the next round

For each required target at $t+1 \le i \le k$, its A copy is blocked by I. A B source at an adjacent index is blocked by coverage. At $i=k$ the other B slot is itself white at round $t$. For $i<k$ that other source is $B_i(c_{i+1})$. If $c_{i+1}=c_i$ it sees the white A copy. Otherwise $c_{i+1}=b_{i-1}$ and it sees the white $B_{i-1}(b_{i-1})$ by II.

### III. Outside vacancies at the next round

Take $v \le t$ or $v>k$ adjacent to $i$ in $[t+2,k]$. Our target $B_v(c_i)$ is white by the boundary observation or III. For $v \le t$, take the largest such $i$. This preserves the target since every such $c_i$ equals $b_v$. The A copy sees $A_i(c_i)$, white by I.

Consider a B source at $w \sim v$ in slot $c_i$. For $w$ in $[t,k]$ use II. Otherwise $w$ differs from $i$. Flipping the two distinct coordinates in reverse order completes the square $w,v,i,j$, where $j$ differs from $v$. If $t<j \le k$, coverage at $w$ blocks the source. Otherwise $B_j(c_i)$ is white by III or the boundary observation, blocking the same source.

Finally the other B slot at $v$ sees a white B slot at $i$ if $i=k$ or $b_i=1-c_i$. In the remaining case $i<k$ and $c_{i+1}=1-c_i$. Complete the square $v,i,i+1,u$. The other slot sees $B_u(c_{i+1})$. If $v>k$, reflection gives $u=v-1 \ge k$. If $v \le t$, maximality of $i$ and $u \sim v$ give $u<i$ or $u>k$. For $u>k$ or $u<t$ use III with $i+1$. For $u=k$ use II. For $t \le u<i$ the opposite-slots rule gives $c_{i+1}=b_u$, so II applies again.

**Conclusion.** The induction leaves both B slots at index $k$ white after round $k$. The upper bound then gives first completion exactly at $k+1=T$.


## Minimum size and scope

### Why no smaller start works

The known cube zero forcing number is due to the AIM Minimum Rank – Special Graphs Work Group, Theorem 3.1, as cited in [Brimkov, Cameron and Grubbs, page 5](https://arxiv.org/pdf/2507.10826#page=5). Here is a self-contained proof over the two-element field.

Let $F_j$ flip bit $j$ of a function's input. Set $M=F_1+\cdots+F_d+(d \bmod 2)I$. The flips commute and each squares to the identity. All cross terms cancel in characteristic two, and the diagonal terms cancel as well. Thus $M^2=0$. Its image lies in its kernel, so the kernel has dimension at least $2^{d-1}$.

A kernel vector that vanishes on a successful start vanishes everywhere. At each forcing source, its row equation determines the only unknown neighbor from values already known to vanish. Restriction of the kernel to the starting set is therefore injective. This requires at least $2^{d-1}$ coordinates. Our construction has exactly that size, completing the proof.

### What Lean checked

The declaration **Quarter.fullInterval** takes just a dimension, a time and the three inequalities in the theorem. Its conclusion includes success at that time, failure of every earlier time and a comparison with every successful start at every time. Edges are single bit flips on functions from Fin d to Bool. All premises of a new force refer to the previous round.

Lean constructs the Gray order recursively. Appending one low bit to $g(i)$ gives the two new words at $2i$ and $2i+1$, in the order given by the parity of $i$ and its complement. The slot rule becomes $c_{2i}=c_i$ and $c_{2i+1}=i \bmod 2$, with unused $c_0=0$. For the size bound, Lean assigns arbitrary binary values on one facet and recovers the other using the row equations of $M$. This explicitly supplies the required independent assignments.

The eight modules compiled with Lean 4.33.1. A fresh kernel replay including dependencies passed. The theorem uses only propext, Classical.choice and Quot.sound. Separately, a C++ replay verified all 8,191 requested starts in dimensions 2 through 14. A Python check tested the three conditions at 175,274 round boundaries through dimension 11.

### Which question is settled?

[Section 6](https://arxiv.org/pdf/2507.10826#page=17) asks whether every integer from 1 through $2^{d-2}$ occurs. The theorem proves this. [Conjecture 4.4](https://arxiv.org/pdf/2507.10826#page=12) also proposes a maximum and no gaps up to the true maximum. [JunHong Ong's six-cube example](https://github.com/junhong128/hypercube-propagation-time-conjecture-counterexample/blob/c1cd253f293f36857608be0c99e59220dcc93e05/derivation.md) takes 17 rounds, exceeding 16. The true maximum and the possibility of gaps beyond the stated interval remain separate questions.

**Credit.** Boris Brimkov, Thomas R. Cameron and Owen Grubbs posed the question in *On the forts and related parameters of the hypercube graph*. Gregory Fairweather proposed studying reflections, folding and the information lost between layers. The construction and blocking argument were developed with AI assistance. Gray order and the paperfolding sequence are classical. Independent scholarly review and priority assessment remain outstanding.
