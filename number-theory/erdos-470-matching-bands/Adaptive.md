# What a missed prime pair costs

Gregory Fairweather · Regis University · 25 December 2026  
AI-assisted research note for review. No claim of priority or institutional endorsement.

**Erdős 470(ii) remains open here.** We give two sufficient tests for a primitive weird number. One uses only the total length of a few large prime gaps. The other uses the sum of squares of the gaps. Both tests also give lower bounds on the number of successful labels.

## 1. Let the dividing point move

For an integer $k\ge1$ let $x=2^{k+1}-1$. For primes $p=2x-u$ and $q=2x+v$ with $0<u<x-1$ and $v>0$, put

$$
F(u)=\frac{u^2}{2(x-u)},\qquad G(v)=\frac{v^2}{2(x+v)}.
$$

A label $t$ succeeds if some such pair satisfies

$$
t<G(v)<F(u)<t+\tfrac12.
$$

Then $2^kpq$ is primitive weird by [PrimeBands.matched](Bands.lean). The [earlier test](README.md) required $G(v)<t+1/4<F(u)$. The ordering itself already suffices. Our contribution here is to use the *failure* of that ordering to locate two empty intervals and to quantify their total cost.

For example, $x=63$, $p=109$, $q=149$ give $3<529/172<289/92<3.25$. Both scores fall below the fixed cut. The resulting number is $519712$. At $x=127$ even equal offsets $u=v=3$ work, giving $0<9/260<9/248<1/2$. In general equal positive offsets satisfying $u^2<x-u$ work at label zero when both endpoints are eligible primes. The window tests below start at label one.

## 2. Two finite inequalities

Choose $1\le N\le x/16$. Cut $I=[2x-3\sqrt{xN},2x+3\sqrt{xN}]$ at the interior primes. The endpoints clip the first and last gaps. Let $g_j$ be these lengths, $B_m$ the sum of the $m$ largest (pad with zeros), and $M=\sum_jg_j^2$. Write

$$
H(z)=\sqrt{z^2+2xz},\qquad D_t=H(t+1/2)-H(t)-1/2.
$$

**Theorem.** For any nonempty set $S$ of unsuccessful labels in $\{1,\ldots,N\}$,

$$
\sum_{t\in S}D_t\le B_{2|S|},\qquad
\sum_{t\in S}\left(\frac{x}{16(t+1/2)}-\frac9{32}\right)< M.
$$

Thus if either inequality fails with $S=\{1,\ldots,N\}$, a match exists. More generally the weights decrease in $t$. If either inequality fails for the last $j$ labels, at most $j-1$ labels can miss. Indeed any $j$ misses would have total weight at least that of those last $j$ labels.

### Proof

Fix a miss $t$, write $a=t+1/2$, and take $c$ to be the maximum of $t$ and the left scores strictly between $t$ and $a$. No left score lies in $(c,a)$ and no right score lies in $(t,c)$, since a right score there would produce a match. This argument includes empty score sets and ties.

The positive inverse offsets are $U(z)=H(z)-z$ on the left and $V(z)=H(z)+z$ on the right. Both increase. Hence the two open intervals

$$
(2x-U(a),2x-U(c)),\qquad (2x+V(t),2x+V(c))
$$

are prime-free. Indeed $a\le3t/2$ gives $H(a)^2\le(3+9/64)xt<4xt$, so $U(a)<x/2$ and $V(a)<3\sqrt{xt}$. These intervals are inside $I$ and the left endpoints exceed $x+1$.

Denote the lengths by $L=U(a)-U(c)$ and $R=V(c)-V(t)$. Adding them gives

$$
L+R=D_t+2(c-t)\ge D_t.
$$

All these intervals have disjoint interiors, by monotonicity on each side and separation across the center. At most $2|S|$ gaps carry the nonempty intervals. Lengths assigned to any one gap sum to at most its length, proving the first inequality. Their squares sum to at most the square of that length, even if several intervals share a gap.

For the second inequality, set $C=(x+a)/H(a)>1$, $r=a-c$, $s=c-t$. Concavity gives $H'(z)\ge C$ for $0<z\le a$. The [Lean proof](Adaptive.lean) uses secants and works at zero too. Consequently

$$
L\ge(C-1)r,\qquad R\ge(C+1)s,\qquad r+s=1/2.
$$

With $A=(C-1)^2$ and $B=(C+1)^2$, use $(A+B)(Ar^2+Bs^2)-AB(r+s)^2=(Ar-Bs)^2$. Writing $d=C^2-1$ gives

$$
L^2+R^2\ge\frac{d^2}{8(d+2)}>\frac{d-2}8>\frac{x}{16a}-\frac9{32}.
$$

The last step uses $d=x^2/[a(a+2x)]>x/(2a)-1/4$. Sum over misses and apply the gap packing argument above. This proves the theorem.

## 3. What would settle part (ii) by this route?

Take $N=\lfloor\sqrt x\rfloor$. Along the prescribed sequence $x=2^{k+1}-1$, **either** of these would suffice

$$
\liminf_{k\to\infty}\frac{B_{2N}}{\sqrt{xN}}<\frac1{\sqrt2}
\quad\text{or}\quad
\liminf_{k\to\infty}\frac M{x\log x}<\frac1{32}.
$$

To see this, $H'(z)=(x+z)/H(z)$, so uniformly for $1\le t\le N$,

$$
D_t=\frac12\sqrt{\frac{x}{2t}}\left(1+O(1/t+\sqrt{t/x})\right).
$$

Summation gives $\sum D_t\sim\sqrt{xN/2}$. The second sum is $(x/16)\log N+O(x+N)$. A strict liminf inequality forces matches at unbounded exponents. Each witness exceeds $2^k$, proving infinitude in that case. The earlier [quarter-cut estimate](Gap-cost.md) gave $1/512$ in the second test. The factor of sixteen compares two sufficient constants. It is not a measured improvement in prime distribution.

Neither liminf inequality is proved for primes. A sequence with the same overall counting asymptotic as primes can meet both boundary constants while failing every tested label. See [why the constants are sharp for general sequences](Sharpness.md).

## 4. Reproducible checks

[The label scan](adaptive-counts.json) uses $m=k+1$ from 5 through 25, $1\le t\le\lfloor\sqrt{x}\rfloor$, and $x+1<p<2x<q<3x$. Among 19,750 pairs $(m,t)$, the fixed test certified 8,468 and the ordered test 11,818. The difference is 3,350 **labels**, with each counted once per exponent. Label zero is recorded separately. These totals use a different pool and unit from the 9,188 pairs in the original scan.

The scan retains the largest eligible left and smallest eligible right scores. These extrema determine both tests. It checks both divisor-sum margins for each output witness and repeats the search by trial division and direct pair enumeration through $m=14$.

[The gap comparison](adaptive-gaps.json) reuses all 97 windows in [the earlier test](gap-results.json). Windows overlap. This is a deterministic comparison, with no statistical independence assumption.

| Sufficient criterion | Windows certifying at least one label |
|---|---:|
| Earlier fixed-quarter squared-gap estimate | 2 |
| Ordered scores, squared-gap estimate | 25 |
| Ordered scores, largest-gap length estimate | 40 |

For $k=31$ and $N=64$ the last two criteria guarantee at least 40 and 64 labels respectively. Direct enumeration gives 64. For the same $k$ and $N=65535$ both bounds are inconclusive even though 64,374 labels succeed. A failed certificate does not rule out matches.

The script rounds the comparison window outward. Extending the interval cannot decrease the sum of the largest $m$ clipped lengths or their second moment. The lower bounds use integer square roots and downward rounding on a grid of step $2^{-32}$. The code checks the bounds against direct counts and checks the original gap totals.

## 5. Verification and credit

[Adaptive.lean](Adaptive.lean) verifies separation, the secant inequality, local costs, finite packing and both finite budget inequalities **given the assignment of lengths to gaps and its capacity bound**. It also verifies the two examples, the equal-offset lemma and the implication from unbounded ordered witnesses to infinitude. The identification and placement of the empty intervals for actual primes, the asymptotics, and the synthetic construction are written proofs. See the [verification record](adaptive-verification.json).

Gregory Fairweather proposed the mirror and probe approach, comparing opposite sides while retaining the information that can change a decision. Here the retained information is the ordering inside a common label. His Catholic Source Mathematics Model supplied the methodological distinction between the intended conclusion and sufficient means. The proof itself uses the hypotheses above. AI systems assisted with algebra, code, literature checks, criticism and drafting. The underlying two-prime criterion predates this work. See [lineage and sources](README.md#lineage-and-scope) and [NOTICE](NOTICE).
