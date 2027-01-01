# Can smaller intervals isolate the first comparison?

Imagine covering up the primes between one fifth and one third of a
square $N=m^2$. Can we recover the [first comparison](FIRST-PAIR.md)
using only primes much farther down?

**Yes, up to a controlled error.** Combine three alternating sums and
the only other rows we need are at or below $N/12$. Every one belongs
to at least two smaller copies of the original interval. The error in
this recovery is $O(m)$, unconditionally.

We can move farther down as $m$ grows. Put $L=1+\lfloor\log m\rfloor$,
using the natural logarithm. [Lean verifies](analytic/OverlapCore.lean)
that at a cost of $O(m\log^2m)$ we need only rows

$$
\boxed{m<j\le \frac{m^2}{15L}.}
$$

Every such row belongs to at least $2L$ original copies. At
$m=16{,}384$, that means **at least 20 copies**. Here a row is an
integer position, including positions where no prime occurs.

![At square root 16,384 the first comparison starts above row 53,687,091. Only rows 16,385 to 1,789,569 remain in the new sum.](figures/interval-window.svg)

The first comparison equals the **negative** of a specified signed sum
on these rows, up to the stated error. Bounding that signed sum itself
by $O(m\log^2m)$ is equivalent to the Riemann hypothesis (RH).
**That estimate remains open.** No assumption on zeta zeros enters
either recovery estimate.

## A row in three pictures

Write $f(x)=\theta(x)-x$ for integer $x\ge0$, where $\theta(x)$
adds the natural logarithms of the primes through $x$. Its increment
$e_j=f(j)-f(j-1)$ equals $\log j-1$ at a prime and $-1$ otherwise.
Give the left interval twice the weight of the right, with opposite signs.

$$
W(N)=2\sum_{N/5<j\le N/4}e_j-\sum_{N/4<j\le N/3}e_j.
$$

This centres the prime sum using the exact counts of integer positions.
Replacing the reference by $N/60$ changes the answer by a
[bounded rounding term](FIRST-PAIR.md).

The copy at scale $d$ is $W(\lfloor N/d\rfloor)$. It uses the interval
$(N/(5d),N/(3d)]$. The first copy is disjoint from all the others,
which end at or below $N/6$. So at a single height no smaller copy can
cancel a row in the first comparison directly.

Instead use the [previous cancellation theorem](analytic/FirstDilation.lean).
For all integer heights, the alternating sum

$$
A(N)=\sum_{d=1}^N(-1)^{d-1}W(\lfloor N/d\rfloor)
$$

has size $O(\sqrt N+1)$. Write $W_d=W(\lfloor N/d\rfloor)$.
Integer division composes exactly, so the first few terms are

$$
\begin{aligned}
A(N)                   &= W_1-W_2+W_3-W_4+W_5-W_6+\cdots,\\
A(\lfloor N/2\rfloor)  &= W_2-W_4+W_6-\cdots,\\
-A(\lfloor N/3\rfloor) &= -W_3+W_6-\cdots.
\end{aligned}
$$

Adding the lines preserves $W_1$ and eliminates $W_2,W_3$.
Every remaining term starts at $d\ge4$ and ends at or below $N/12$.
The full combination still has size $O(\sqrt N+1)$.

![The weights in the three sums cancel at quotients 6 through 11. Quotients 3 and 4 keep their original weights. At 12 the weight is two.](figures/interval-overlap.svg)

## The exact weights

Fix a row $j$ and put $q=\lfloor N/j\rfloor$. The original copies that
contain it are precisely the integers $q/5<d\le q/3$. Their number is
$\lfloor q/3\rfloor-\lfloor q/5\rfloor$, always at least two for $q\ge12$.
Multiplicity here counts membership **before** we change the weights.

For an endpoint with divisor $a$, the first $\lfloor q/a\rfloor$
copies reach the row. Their alternating signs add to one if this count
is odd and zero otherwise. With $P_a(q)=\lfloor q/a\rfloor\bmod 2$,
the weights for the single height and then for all three are

$$
c(q)=3P_4(q)-2P_5(q)-P_3(q), \qquad
h(q)=c(q)+c(\lfloor q/2\rfloor)-c(\lfloor q/3\rfloor).
$$

The [single-height weights](analytic/OverlapMask.lean) have least period
120, sum to zero over a period and vanish in 32 classes. The
[three-height weights](analytic/OverlapDeep.lean) have least period
720 and absolute value at most six. At $q=9$ the three contributions
are $-3,+2,+1$, so even this doubly covered row disappears. The first
survivors after $W_1$ have $h(12)=h(13)=h(14)=2$.

The [exact identity](analytic/OverlapFilter.lean) is

$$
A(N)+A(\lfloor N/2\rfloor)-A(\lfloor N/3\rfloor)
=W(N)+\underbrace{\sum_{j\le N/12}h(\lfloor N/j\rfloor)e_j}_{T(N)}.
$$

This works for any sequence $f$ with $f(0)=0$. The bound on the left
uses the prime error. At squares the [signed test](analytic/OverlapCriterion.lean)
$|T(m^2)|=O(m\log^2m)$ is equivalent to RH. We may even
[drop rows through $m$](analytic/OverlapWindow.lean) at cost
$6(\log 4+1)m$.

### Why the signs matter

Suppose $N=(60t)^2$ for an integer $t\ge1$. Every even row in
$(N/15,N/12]$ is composite and has weight two. There are $N/120$
such rows. They alone give the [unconditional lower bound](analytic/OverlapAbsolute.lean)

$$
\sum_{j\le N/12}|h(\lfloor N/j\rfloor)e_j|\ \ge\ N/60.
$$

This grows faster than $m\log^2m$. Taking absolute values row by row
in the three-height argument loses too much. The observation concerns
this particular sum and leaves open cancellation within or between bands.

## Moving the overlap threshold

The three heights are the beginning of a triangular elimination.
At stage $r$ the sum $A(\lfloor N/r\rfloor)$ starts at $W_r$
with coefficient one. All its later indices are multiples of $r$.
We can therefore remove $W_r$ without changing the earlier terms.

More precisely, write $s(u)=(-1)^{u-1}$ and take $a_1=1$. For $d>1$ set

$$
a_d=-\sum_{\substack{r\mid d\\r<d}} a_r s(d/r),\qquad
b_K(d)=\sum_{\substack{r\mid d\\r\le K}} a_r s(d/r).
$$

Then $b_K(1)=1$ and $b_K(d)=0$ for $2\le d\le K$.
For $K=3$ the multipliers are exactly $1,1,-1$.
The [depth proof](analytic/OverlapDepth.lean) establishes a single
constant $C$ for all $K\ge1$ and $N\ge0$ such that

$$
\left|W(N)+\sum_{K<d\le N} b_K(d) W_d\right|
\le C K^2(\sqrt N+1).
$$

To see the cost, let $B(K)=\sum_{r\le K}|a_r|$. Group the proper
divisors by $u=d/r$. This gives
$B(K)\le1+\sum_{u=2}^K B(\lfloor K/u\rfloor)$. Strong induction
bounds this by $K^2$, because

$$
1+\sum_{u=2}^K \lfloor K/u\rfloor^2
\le 1+K^2\sum_{u=2}^K\left(\frac1{u-1}-\frac1u\right)
=1+K^2-K\le K^2.
$$

Now use $K=5L-1$ at $N=m^2$. This makes $K=O(\log m)$.
It is a convenient choice for counting overlaps. Every surviving
smaller copy has $d\ge5L$, so $j\le N/(15L)$ and $q\ge15L$.
At least $2L$ original intervals contain each such row. The estimate
above already fits the $O(m\log^2m)$ allowance.

### A single signed sum to bound

Group the [remaining comparisons by row](analytic/OverlapSupport.lean).
Their weight on the retained range has two equal expressions,

$$
H_K(q)=\sum_{q/5<d\le q/3} b_K(d)
  \begin{cases}2 & 4d\le q,\\-1 & 4d>q\end{cases}
=\sum_{r\le K}a_r\,c(\lfloor q/r\rfloor).
$$

The [second expression](analytic/OverlapWeight.lean) gives
$|H_K(q)|\le3K^2$ uniformly in $q$. Since
$\sum_{j\le m}|e_j|\le\theta(m)+m\le(\log 4+1)m$,
dropping all rows through $m$ also costs $O(m\log^2m)$.
Define the final sum

$$
S(m)=\sum_{m<j\le m^2/(15L)}H_K(\lfloor m^2/j\rfloor)e_j.
$$

All the floor endpoints are included in the
[Lean proof](analytic/OverlapCore.lean). In particular the sum is
zero when the upper endpoint does not exceed $m$. The two conclusions
have different logical roles.

* **Proved unconditionally.** $|W(m^2)+S(m)|=O(m\log^2m)$.
* **Equivalent to RH.** $|S(m)|=O(m\log^2m)$.

The fraction of all $m^2$ rows in this range is at most $1/(15L)$
and tends to zero. This count alone does not control the sum. Its
weights depend on $m$, and the rows correspond to unequal lengths
in the quotient coordinate.

## A finite check

The [verifier](interval_overlap.py) computes the weights both ways,
tests the three-height identity on integer data at every height
from 0 to 2,048 and compares the growing tail with a direct sum
for $2\le m\le200$. These are exact integer checks once the cutoff
is selected. The following examples use floating-point logarithms.
The last column divides $|S(m)|$ by $m\log^2 m$.

| $m$ | $K$ | Rows in range | Nonzero weights | $S(m)$ | Ratio |
|---:|---:|---:|---:|---:|---:|
| 100 | 24 | 33 | 28 | 70.0942 | 0.033051 |
| 256 | 29 | 472 | 442 | −369.6777 | 0.046963 |
| 1,024 | 34 | 8,962 | 8,391 | 1,132.4932 | 0.023019 |
| 4,096 | 44 | 120,179 | 116,853 | 1,249.6839 | 0.004410 |
| 16,384 | 49 | 1,773,185 | 1,730,627 | −14,336.2936 | 0.009292 |

Run the following from the repository root with Python 3.10 or later,
then [build and audit the Lean results](analytic/README.md).

~~~sh
python3 interval_overlap.py
python3 interval_overlap_figure.py
~~~

## What could yield cancellation?

For a fixed quotient $q$ the rows form the interval
$(N/(q+1),N/q]$. Its signed error is exactly the difference of two
values of $f$. A next test is to keep those differences intact and
compare neighbouring bands with opposite weights. How much survives
after summing them in groups $Q\le q<2Q$? The zero mean of $c$
over a period cannot answer that question by itself. It gives equal
weight to each quotient, whereas the bands shrink with $q$.
