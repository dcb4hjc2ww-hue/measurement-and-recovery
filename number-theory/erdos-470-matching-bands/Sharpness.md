# Why overall density cannot decide these matches

Gregory Fairweather · Regis University · 25 December 2026  
Companion to [What a missed prime pair costs](Adaptive.md). Written proof for review.

**Proposition.** There is a set $A$ of positive integers with counting function $A(X)\sim X/\log X$ and sum of squared consecutive gaps through $X$ of order at most $O(X\log X)$, with the following properties. For every sufficiently large $x=2^m-1$, put $N=\lfloor\sqrt x\rfloor$. Use elements of $A$ as candidates in place of primes in the ordered-score test. All labels $1,\ldots,N$ miss. In the clipped window $I=[2x-3\sqrt{xN},2x+3\sqrt{xN}]$, its gap lengths satisfy

$$
\frac{B_{2N}}{\sqrt{xN}}\longrightarrow\frac1{\sqrt2},
\qquad \frac{M}{x\log x}\longrightarrow\frac1{32}.
$$

Here $B_{2N}$ sums the largest $2N$ lengths and $M$ sums all squared lengths. This gives simultaneous sharpness of the two leading constants for general sets in these windows. It says nothing adverse about the actual primes, labels outside this range or other ways to construct primitive weird numbers.

## Construction

Start with $A_0=\{\lfloor n\log n\rfloor:n\ge2\}$. The sequence is strictly increasing, its inverse is asymptotic to $X/\log X$ by substitution, and its gaps near $X$ are $O(\log X)$ by the mean value theorem. Start sufficiently far along the sequence of centers that the windows are disjoint. This is possible because the radii are $O(x^{3/4})$ while consecutive centers are separated by order $x$.

At each center and for each $1\le t\le N$, remove every point of $A_0$ on the left with $t+1/4<F<t+1/2$ and on the right with $t<G<t+1/4$. The inverse formulas in [the proof](Adaptive.md) put all the relevant bands inside the window. Among the survivors in the open half-unit band, every left score is at most $t+1/4$ and every right score is at least $t+1/4$. Even a tie cannot pass the strict test.

Only $O(X^{3/4})$ integers through $X$ belong to the modified windows, by summing a geometric series over centers of size $O(X)$. Hence the resulting set $A$ still has $A(X)\sim X/\log X$.

## Size of the gaps

With $H(z)=\sqrt{z^2+2xz}$, write $U(z)=H(z)-z$ and $V(z)=H(z)+z$. The two deleted lengths for label $t$ are

$$
\ell_t=U(t+1/2)-U(t+1/4),\qquad r_t=V(t+1/4)-V(t).
$$

Both have the uniform estimate

$$
\frac14\sqrt{\frac{x}{2t}}\left(1+O(1/t+\sqrt{t/x})\right).
$$

Indeed $H'(z)=(x+z)/H(z)=\sqrt{x/(2z)}(1+O(z/x))$ on these bands. Replacing $z$ by $t$ in the leading term costs a relative $O(1/t)$, and the added slopes $\pm1$ cost a relative $O(\sqrt{t/x})$. Thus

$$
\sum_{t=1}^N(\ell_t+r_t)\sim\sqrt{xN/2},\qquad
\sum_{t=1}^N(\ell_t^2+r_t^2)=\frac{x}{16}\log N+O(x).
$$

For the second estimate the error per label is $O(x/t^2+\sqrt{x/t})$, which sums to $O(x)$.

Each removed interval produces a distinct gap. In fact both inverse derivatives on $[1,N+1/2]$ are bounded below by a positive constant times $x^{1/4}$ for large $x$. Each hole has score width $1/4$, and successive holes on the same side have intervening score width $3/4$. The two sides are separated by order at least $\sqrt{x}$. The outermost holes stay away from the window boundary since $V(N+1/2)/\sqrt{xN}\to\sqrt2<3$. All these spacings dominate the original $O(\log x)$ gaps.

Consequently the largest $2N$ gaps are precisely the holes enlarged by at most $O(\log x)$ at each end. The aggregate length correction is $O(N\log x)$ and the squared-length correction is $O(\sqrt{xN}\log x+N\log^2 x)=o(x)$. All other clipped gaps contribute $O(\sqrt{xN}\log x)=o(x)$ to the second moment. Now $\log N=\tfrac12\log x+o(1)$ gives the two limits. Summing the enlarged gaps' squared costs over geometrically spaced centers gives $O(X\log X)$ through $X$. Unmodified gaps satisfy the same bound by their maximum length times their total length. This proves the proposition.

## What remains

Increasing either sufficient constant strictly would admit this example while predicting matches that never occur in the stated label range. To go further one can seek information specific to primes, use more than these two summaries, or change the pool of labels. This example does not rule out a proof using a stronger global estimate with a suitable constant.
