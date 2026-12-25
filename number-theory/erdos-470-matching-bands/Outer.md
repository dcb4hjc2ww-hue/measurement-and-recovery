# Four nearby primes and the cost of a miss

Gregory Fairweather · Regis University · 25 December 2026  
AI-assisted research note for review. No claim of priority or institutional endorsement.

**Result.** We test at most four prime pairs per label by bracketing two real numbers. If these tests fail everywhere, the local sum of squared prime gaps has leading coefficient at least **1/13**, compared with **1/32** for the [ordered-score test](Adaptive.md). The tests differ. No unconditional estimate beating the new threshold is proved here.

## The experiment and its exact target

Fix integers $k,t$ with $k\ge1$, $x=2^{k+1}-1$ and $1\le t\le x/16$. Write

$$
H(z)=\sqrt{z^2+2xz},\quad U(z)=H(z)-z,\quad V(z)=H(z)+z,
$$

$$
A=U(t),\quad B=U(t+1/2),\quad C=V(t)=A+2t,\quad D=B-A.
$$

Bracket $2x-B$ and $2x+C$ with the nearest prime on either side, within the search window below. Discard candidates outside $x+1<p<2x<q$. An absent prime simply supplies no pair. For each of the at most four pairs put

$$
u=2x-p,\quad v=q-2x,\quad h=(u-v)/2+t,\quad E=x(p+q+1)-pq.
$$

A hit requires $h\ge0$ and $x+hq<E<(h+1)p$. The primes are odd, so $h$ is integral. The [divisor criterion](Solution.lean) proves that $2^kpq$ is primitive weird. Indeed $E>0$, and a representation $E=ap+bq+c$ with nonnegative integral coefficients and $c\le x$ is impossible. If $a+b\le h$ it is too small, and otherwise it is too large.

For example, $k=7$, $x=255$, $t=9$, $p=449$, $q=587$ give $h=1$ and $842<872<898$. Lean checks **33,736,064** directly. The two old scores fall on opposite sides of the whole target band, with $F=u^2/[2(x-u)]>9.5$ and $G=v^2/[2(x+v)]<9$. They cannot pass the old common-label rule.

## Why the boundaries work

Write $s=u-B$, $r=C-v$. Both positive directions now point out of the old score intervals. Set

$$
K=3+2(D+2t+1)/A,\qquad L=D/(K-1).
$$

We restrict the proof to $-D<s,r<L$, where $0<L<D/2$. The following three inequalities suffice for a hit.

$$
D+s+r\ge0,\qquad Kr<D+s,\qquad Ks<D+r.
$$

The first gives $2h\ge0$. For the others, $AC=2tx$ and $B(B+2t+1)=(2t+1)x$ give

$$
2(E-x-hq)=v(D+s-r)-2Ar,\qquad
2((h+1)p-E)=u(D+r-s)-2(B+2t+1)s.
$$

Since $u>A$ and $v>A-D/2$, both $1+2(B+2t+1)/u$ and $1+2A/v$ are at most $K$. For the latter use $D<A$ and $1/(1-y/2)\le1+y$ for $0\le y\le1$. Thus the respective margins are positive for nonnegative $r,s$. A negative displacement makes its own margin positive directly, since $D+s,D+r>0$.

Neither boundary can be prime. An odd prime at the left would make $B$ odd, contradicting $B^2=(2t+1)(x-B)$ modulo two. On the right an odd $C$ contradicts $C^2=2t(x+C)$. This lets us join empty intervals across each boundary.

## A lower bound from four missing comparisons

Define the two inward distances to the nearest primes, capped at $D$, and the two outward distances capped at $L$. Use the cap if there is no nearer prime. Call the side with the smaller outward distance the first side. Denote its inward and outward distances by $a,s$ and the opposite distances by $b,r$, so $0<s\le r\le L$. Here the letters $s,r$ denote positive distances. The sufficient test above is symmetric, so either naming works.

If all four comparisons fail, then

$$
a+b\ge D,\qquad Ks\ge D-b,\qquad Kr\ge D+s.
$$

1. Otherwise $(-a,-b)$ succeeds. Both distances would be strictly below their caps.
2. If $Ks<D-b$, then $(s,-b)$ succeeds. In particular $s<D/K<L$ and $b<D$.
3. If $Kr<D+s$, then $r<L$ since $KL=D+L$ and $s\le L$. The pair $(s,r)$ succeeds because $Ks\le Kr<D+s\le D+r$.

The two joined empty intervals have lengths $P=a+s$ and $Q=b+r$. Adding the three inequalities with weights $K-1,1,1$ gives

$$
(K-1)P+KQ\ge(K+1)D.
$$

Cauchy–Schwarz now gives the per-label bound

$$
P^2+Q^2\ge f(K)D^2,\qquad f(K)=\frac{(K+1)^2}{(K-1)^2+K^2}.
$$

This is the gain from counting a joined interval once at its full length. Squaring its two pieces separately loses the cross term.

The constant is sharp for these three relaxed inequalities. Put $J=K^2+(K-1)^2$, $a=K(K-1)/J$, $b=1-a$, $s=a/K$, $r=(1+s)/K$. Then $0<s<r<L$ for $D=1$ since $s<1/K<1/(K-1)$. All three constraints bind and $P/Q=(K-1)/K$. This need not be achievable by prime gaps.

The four comparisons need not find every pair. As a control in the normalized sufficient test with $D=1,K=3$, try first-side distances $1/5,3/10$ and opposite distance $2/5$. The nearer pair fails by equality, while $3/10,2/5$ passes. This is a real-coordinate example only. The actual finite count below also shows why we retain complementary searches.

## Counting without overlap

For $1\le t\le N\le x/16$ use the window $I=[2x-3\sqrt{xN},2x+3\sqrt{xN}]$. Cut it at all interior primes. Let $M$ be the sum of squared lengths of the pieces, including the two end pieces when there are cuts.

The possible left offsets are in $(A,B+L)$ and right offsets in $(C-L,C+D)$. Since $U(z)/\sqrt z=\sqrt{z+2x}-\sqrt z$ is decreasing, $D/A\le1/(4t)$. Hence $B+L\le11A/8\le(11/8)\sqrt{2xt}<x/2$. Also $C-L>0$ and $C+D<V(t+1/2)<3\sqrt{xt}$ by $t+1/2\le3t/2$ and $16t\le x$. All these intervals are inside the window and admit the required prime sizes.

Successive left intervals are disjoint because $U(t+1)-B>D/2$. Put $T=U(t+1)$. Subtracting the inverse identities gives

$$
(B-A)(A+B+2t)=x-B=(T-B)(B+T+2t+2).
$$

Since $U(y)/y$ decreases and $t+1\le2t$, we have $T<2A$. Thus $2(A+B+2t)>B+T+2t+2$, proving the claim. For the right intervals, $V'=U'+2$ is decreasing, so $V(t)-V(t-1/2)>D$ for the current label. The previous right interval ends before $V(t-1/2)$.

For any set $S$ of missed labels, these disjoint open intervals lie in the clipped prime gaps. If several occur in a single gap, the sum of their squares is at most the square of its length. Consequently

$$
M\ge\sum_{t\in S} f(K_t)D_t^2.
$$

## What would settle part (ii) by this route?

Take $N=\lfloor\sqrt x\rfloor$ for sufficiently large $x$. Uniformly in this range, integrating $U'$ gives

$$
D_t=\tfrac12\sqrt{x/(2t)}\,[1+O(1/t+\sqrt{t/x})],\qquad K_t=3+O(1/t+\sqrt{t/x}).
$$

Since $f(3)=16/13$, summing with $\sum_{t\le N}1/t=\tfrac12\log x+O(1)$ gives a cost of at least $x\log x/13-O(x)$ for total failure. Thus

$$
\liminf_{k\to\infty} \frac{M}{x\log x}<\frac1{13}
\quad\Longrightarrow\quad
\text{infinitely many primitive weird numbers}.
$$

Infinitely many successful exponents give distinct numbers by their exact powers of two. The strict liminf hypothesis is **unproved**. This argument supplies no odd weird number and no unconditional proof of [Erdős 470(ii)](https://www.erdosproblems.com/470). It leaves the [old sharpness example](Sharpness.md) intact, since the new test uses additional candidates. For the synthetic sequence, take the two open outward intervals of width $D/K$ immediately outside the boundaries. The earlier synthetic deletions avoid both intervals. Their first strips have widths of order at least $x^{1/4}$, exceeding the synthetic spacing $O(\log x)$, so an outward pair survives for each large-scale label there. This is a statement about coverage in a model sequence only.

## Replay and scope

For the separate strip experiment take $K_0=3+2D/A+2(2t+1)/B$ and $z_0=0$, $z_{j+1}=(D+z_j)/K_0$. Use both outward distances in the **same** open strip $(z_j,z_{j+1})$. For these positive displacements $u>B$, so the smaller coefficient suffices. In the code, bounds on the two roots with denominator $2^{32}$ define a conservative recurrence with $K_0z_{j+1}\le D+z_j$. The rounded cuts need not coincide with ideal cuts. Integer inequalities check every accepted pair.

| Search over $x=2^m-1$, $5\le m\le25$ | Successful labels |
|---|---:|
| Earlier ordered score | 11,818 |
| Six outward strips alone | 6,045 |
| Ordered or strips | 13,361 |
| Nearest boundary comparisons alone | 14,785 |
| Union of all three | 14,819 |

The denominator is 19,750 labels $(m,t)$ with $t\le\lfloor\sqrt x\rfloor$. Both new tests restrict to the 19,738 labels with $16t\le x$. The nearest search uses a window rounded outward to whole integers, so it can also find extra valid pairs outside the proof intervals. Counts refer to labels, not distinct primitive weird numbers. The strips checked 27,115 prime pairs. See [code](outer_scan.py) and [results](outer-results.json).

[Outer.lean](Outer.lean) checks the algebra of both margins, the integer implication, the example and the weighted square inequality under their hypotheses. The bracketing argument, interval placement beyond the algebraic separation lemma, summation and asymptotics are written proofs. See the [README](README.md) for replay, prior work and attribution.

Gregory Fairweather proposed the mirror and probe approach. His Catholic Source Mathematics Model motivated distinguishing a chosen measurement from the conclusion required. Here that distinction led to testing both sides of a boundary and asking what a failed test forces. AI assisted with derivation, formalization, computation and editing. Four OpenAI API reviews included a derivative-free separation argument, the sharp relaxed example and the nearest-pair control. The proofs above give the checks independently of those reviews.
