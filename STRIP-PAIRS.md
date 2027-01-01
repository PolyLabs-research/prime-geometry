# Where does excess growth get paid back?

The [staircase criterion](STAIRCASE-RH.md) reduces the Riemann hypothesis
(RH) to controlling the error in a least common multiple of square
differences. Can we explain that control by looking at the growth between
one square height and the next?

**Consecutive strips can reinforce each other.** From height 64 to 144,
four successive strips all grow faster than predicted. We found a
different grouping for which Lean proves cancellation without assuming
RH. It leaves a signed comparison of neighbouring intervals in the first
third of the staircase.

![Four consecutive square strips give excess growth of 10.864. At height 144 the first remaining pair compares rows 29 to 36 against rows 37 to 48.](figures/strip-pairs.svg)

## What is being added?

At height $k$, write

$$
R_k=\operatorname{lcm}\{i^2-j^2:0\le j,\ j+2\le i\le k\},
\qquad E(k)=\log R_k-3k .
$$

A **row** contributes $e_j=E(j)-E(j-1)$. A **strip** has $2m+1$
rows, from $m^2+1$ to $(m+1)^2$. Its excess growth is

$$
B_m=\sum_{j=m^2+1}^{(m+1)^2}e_j=E((m+1)^2)-E(m^2).
$$

[Lean verifies](analytic/StripSigns.lean) that $B_2,B_3<0$, that
$B_8,B_9,B_{10},B_{11}>0$, and that the latter four sum to more than 10.
The plotted decimals give an indication of their sizes. The sign proofs
compare integers against powers of two.

There is one simple source of cancellation. The [LCM correction](analytic/StripLoss.lean)
$\log D_k=\psi(k)+\psi(2k)-\log R_k$ disappears from every interior
endpoint when we sum consecutive strips. Between $a^2$ and $b^2$, for
$3\le a\le b$, the two remaining corrections differ by at most
$12\log^2 b$. This leaves the fluctuations of the two prime-power sums.

## A sum we can bound without RH

Fix the final height $N$. Take the error at $N$, subtract the error at
half-height, add the error at one third, and keep alternating. Round
each height down. Write

$$
A_N(f)=\sum_{d=1}^{N}(-1)^{d+1}f(\lfloor N/d\rfloor).
$$

Each row $j$ of $E$ appears in the first $\lfloor N/j\rfloor$ terms.
So it survives exactly when that count is odd. In particular **all rows
above $N/2$ survive**. [Lean proves](analytic/StairCancellation.lean)

$$
\boxed{\left|\sum_{\substack{1\le j\le N\\\lfloor N/j\rfloor\ \mathrm{odd}}}
e_j\right|=|A_N(E)|\le 100\sqrt N\log^2 N\qquad(N\ge2).}
$$

The constant is loose. The important point is the order of growth.
The number of selected rows differs from $N\log 2$ by at most
$4(\lfloor\sqrt N\rfloor+1)$.

### Why this works

1. For $\psi$, the sum over all integer quotients equals $\log(N!)$.
   A prime power $p^a$ contributes $\log p$ once for each multiple at
   most $N$. Subtracting twice the even denominators gives the
   [factorial identity](analytic/AlternatingPsi.lean)
   $A_N(\psi)=\log(N!)-2\log(\lfloor N/2\rfloor!)$. The central
   binomial coefficient bounds its distance from $N\log 2$ by
   $\log(N+1)$.
2. For the line $f(j)=j$, [the same leading term](analytic/AlternatingLinear.lean)
   occurs. Up to twice the integer square root, replace the floors by
   real quotients and bound the rounding error. The remaining decreasing
   alternating sum costs only the size of its first term.
3. The staircase uses $\psi(k)$ and $\psi(2k)$. In applying the identity
   at $N$ and $2N$, doubling a floor can lose one row. Together with
   $\log D_k$, the [correction at quotient $j$](analytic/AltStair.lean)
   is bounded by $3\log^2(2N)$ for $1\le j\le 2N$.
4. Consecutive equal quotients cancel in pairs. There are at most
   $2\lfloor\sqrt{2N}\rfloor$ distinct positive quotients at height
   $2N$. The [general bound](analytic/AlternatingBound.lean) therefore
   controls the total correction at the required scale.

## The rows that remain

Use the proved estimate twice, at $N$ and at $\lfloor N/2\rfloor$.
The first sum tests whether $q=\lfloor N/j\rfloor$ is odd. The second
tests whether $\lfloor q/2\rfloor$ is odd. To count every row exactly
once, restore omissions and subtract double counts.

| $q\bmod 4$ | First sum | Second sum | Residual coefficient |
|---:|---:|---:|---:|
| 0 | 0 | 0 | $+1$ |
| 1 | 1 | 0 | $0$ |
| 2 | 0 | 1 | $0$ |
| 3 | 1 | 1 | $-1$ |

Let $P(N)$ be the signed sum using the last column. The
[exact decomposition](analytic/StripCriterion.lean) is

$$
E(N)=A_N(E)+A_{\lfloor N/2\rfloor}(E)+P(N).
$$

Every term of $P(N)$ lies at $j\le N/3$. The selected fraction of
all rows tends to **$1-\pi/4$, approximately 21.46%**.
The complementary intervals have total limiting fraction
$1-1/3+1/5-1/7+\cdots=\pi/4$.
[Lean checks the limit](analytic/PairDensity.lean), including endpoints.
The density describes how many rows carry a coefficient. It gives no
percentage bound on their share of the error.

## How many pairs do we need?

Each pair compares the rows with quotient $4r$ against the rows with
quotient $4r-1$. If $a=\lfloor N/(4r+1)\rfloor$,
$b=\lfloor N/(4r)\rfloor$ and $c=\lfloor N/(4r-1)\rfloor$, put

$$
P_r(N)=[E(b)-E(a)]-[E(c)-E(b)]=2E(b)-E(a)-E(c).
$$

The intervals can have different lengths. At $N=144$ the first pair
uses $a=28$, $b=36$, $c=48$. The [paired sum](analytic/PairedBands.lean)
is exactly $P(N)=\sum_{r=1}^N P_r(N)$.

The discarded pairs have disjoint interiors and sit below
$\lfloor N/(4K+3)\rfloor$. The total variation of the error up to
height $h$ is at most $\log R_h+3h\le21h$, using monotonicity and
Chebyshev's elementary upper bound. Thus, [for any cutoff $K\le N$](analytic/PairTail.lean),

$$
\sum_{r=K+1}^N |P_r(N)|\le21\left\lfloor\frac N{4K+3}\right\rfloor .
$$

At $N=m^2$ we can stop at $K=\lfloor m/4\rfloor$. The tail costs at most
$21m$ even if all its signs agree. This gives the **Lean-verified equivalence**

$$
\boxed{\mathrm{RH}\iff
\left|\sum_{r=1}^{\lfloor m/4\rfloor}P_r(m^2)\right|
=O(m\log^2 m).}
$$

## Do we need cancellation between pairs?

For each $m$, sum only over $1\le r\le\lfloor m/4\rfloor$. Measure
the total size $L_m=\sum_r |P_r(m^2)|$ and the weighted second moment
$Q_m=\sum_r r P_r(m^2)^2$. Cauchy–Schwarz gives

$$
L_m^2\le(1+\log m)Q_m .
$$

[Lean proves](analytic/PairMoment.lean) that **either** $L_m=O(m\log^2 m)$
**or** $Q_m=O(m^2\log^3 m)$ would suffice. Both are stronger targets
than bounding the signed sum. We have not proved either estimate uniformly.

| $m$ | Pairs | Signed sum | $L_m$ | $L_m/(m\log^2 m)$ | $Q_m/(m^2\log^3 m)$ |
|---:|---:|---:|---:|---:|---:|
| 16 | 4 | −7.951 | 30.907 | 0.251289 | 0.097954 |
| 64 | 16 | 71.496 | 103.676 | 0.093658 | 0.021389 |
| 128 | 32 | −18.892 | 190.809 | 0.063320 | 0.011611 |
| 512 | 128 | −33.640 | 2,058.842 | 0.103328 | 0.022971 |
| 2,048 | 512 | −327.052 | 11,212.945 | 0.094179 | 0.018505 |

The [finite interval check](strip_checks.py) covers **every** $4\le m\le2048$.
Throughout this range the two ratios are below $0.252$ and $0.1$
respectively. The first ratio attains its unique maximum in this range
at $m=16$. At $m=2048$, only 2.92% of the absolute total survives after
adding signs. The table uses rounded numerical values.

The interval check is separate from Lean. For each prime contribution
it finds the integer $b$ with $2^b\le p^{256}<2^{b+1}$ and uses
$0.693147<\log 2<0.693148$. It sums lower and upper bounds over the
two intervals of each pair and compares rational numbers. The finite
data cannot establish the proposed asymptotic bounds.

[The next investigation](DYADIC-MOMENTS.md) groups the weighted squares
by doubling the pair index. Lean proves a bound for the later blocks
and an equivalent signed criterion keeping only the indices that
satisfy $r\log^2 m<m$. It also shows that replacing the staircase
by sums over primes costs only $O(m)$ across these indices.

[Lean build and audit](analytic/README.md) · [Finite checks](strip_checks.py) · [Plot generator](strip_figure.py)
