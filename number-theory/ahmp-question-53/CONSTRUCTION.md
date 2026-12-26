# How to choose the primes

The short [proof for the first example](README.md) uses a gap between possible sums. We can choose two primes so that the excess is forced into such a gap. The construction is conditional on finding the primes. Both examples below are unconditional.

## The gap test

Let $H=2^k$, $M=2H-1$, $n=Hpq^b$ with primes $p<q$, integer $b\ge1$ and $k\ge0$. Let $E=\sigma(n)-2n$. Suppose an integer $j\ge0$ satisfies

$$
M+jq<E<(j+1)p.
$$

Then $n$ is primitive weird. See `AHMP.gap_criterion` in [Question53.lean](Question53.lean).

**Proof.** Any subset sum of divisors is of the form $x+py+qz$ with nonnegative integer coefficients and $x\le M$. The divisors of $H$ contribute at most $M$. Each remaining divisor is divisible by $p$ or $q$ and can be assigned to one of them. Splitting on $y+z\le j$ or $y+z\ge j+1$ excludes $E$ even with unrestricted coefficients $y,z$. The excess is positive, and a sum of proper divisors equal to $n$ would leave a sum equal to $E$. Thus $n$ is weird.

Here is why the same gap also gives primitivity. Write $t=pq^b$. The inequalities imply $j(q-p)<p-M$, so $j+1\le p\le q$ and $E<t$. Suppose a proper divisor $d$ is abundant and put $r=n/d>1$. Remove the multiples $rc$ for all $c\mid d$ from the set of all divisors of $n$. If $R$ is the remaining sum, then

$$
E=R+r\big(\sigma(d)-2d\big).
$$

If $r$ does not divide $t$, then $t$ remains in the sum, giving $R\ge t>E$. Otherwise $r$ has a prime factor among $p,q$. Adding $r(\sigma(d)-2d)$ to $R$ just increases a coefficient of $p$ or $q$ in the permitted form. That would represent $E$, again impossible. No proper divisor is abundant. This finishes the proof.

The argument extends the gap method of Amato, Hasler, Melfi and Parton to a repeated largest prime. [Prior work](PRIOR_ART.md) describes the overlap.

## A symmetric choice

Set $A=2H$. Choose an integer $u\ge2$ for which

$$
p=2A-1-u,\qquad q=2A-1+u
$$

are odd primes and $u^2(2u-1)<A$. Then $Hpq^2$ answers Question 5.3. This is `AHMP.symmetric_pair`.

**Proof.** Set $h=u^2-u$, $d=A-u^2$ and $L=A-u=h+d$. Direct expansion gives $p=M+L$ and $M(p+1)=Lq-d$. Hence for $n=Hpq^2$,

$$
\begin{aligned}
E&=M(p+1)(q^2+q+1)-Apq^2\\
 &=-Lq^2+(Lq-d)(q+1)=hq-d.
\end{aligned}
$$

The two distances to the ends of the gap are

$$
E-[M+(h-1)q]=u^2+u,\qquad hp-E=A-u^2(2u-1).
$$

Both are positive. Take $j=h-1$ in the gap test. Since $2<p<q$, the largest prime factor is $q$ and it occurs exactly twice.

| $k$ | $u$ | $p$ | $q$ | $j$ | $E$ | $n$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 4 | 4,091 | 4,099 | 11 | 47,156 | 70,385,835,920,384 |
| 14 | 16 | 65,519 | 65,551 | 239 | 15,699,728 | 4,612,600,506,022,608,896 |

## Minimum in this construction

If $k\ge11$, then $H\ge2048$ and $2u\le u^2<A$ gives $q>p\ge4096$. Consequently $Hpq^2\ge2048\cdot4096^3$, already larger than the first example. Otherwise $A\le2048$ forces $u\le10$ since $11^2\cdot21=2541$. In the remaining $11$ by $11$ table of nonnegative parameters, the size conditions and trial divisors from 2 through 17 eliminate every pair except $(10,4)$. Lean checks this finite elimination in the kernel, then proves `AHMP.symmetric_minimum`. The separate [exhaustive search](SEARCH.md) allows arbitrary factorizations.

No assertion about infinitely many admissible prime pairs is needed or proved.
