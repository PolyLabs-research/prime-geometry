# Can the widths cancel each other?

The [paired estimate](UPPER.md) kept the signs of many prime errors
until they were combined at one width. Then it charged every width
separately. At the first reversal this worked well in two examples.
**Does it still work if the reversal takes longer?**

We tested every shift from 1 to 4,096 at both heights. The cost of
charging each width separately first exceeds our target at shifts
457 and 384. A different grouping stays below it throughout both
scans. Write each width as an odd number times a power of two. Add
the contributions with the same power of two **before** taking
absolute values. This leaves just 18 signed totals in each example.

We also found a direct route to the starting value. At each width,
take the change over exactly half its own period. The sum of those
changes gives **minus twice the original reading**. This identity
includes every row and requires no estimate of the waiting time.
A uniform bound on the resulting class totals remains open.

![The ungrouped cost passes the target in both scans. Eighteen classes stay below it. The lower plots show signed class contributions at the starting point.](figures/common-shifts.svg)

## Why use powers of two?

Take widths 6 and 12. Increasing the starting offset by 12 flips
the width-12 contribution and leaves the width-6 contribution
unchanged. Their product therefore cancels when we average these
two starting positions. This works for any fixed number of steps,
since each step in the run obeys the same sign rule.

It also works for widths that do not divide one another. For 6 and
20, a shift of 60 takes ten steps of width 6 and three of width 20.
One count is even and the other odd. If two widths contain the
same power of two, every common multiple takes counts of the same
parity. We keep all interactions within each such class.

Here is the general argument. Let $k(u)$ be the exponent of 2 in
$u$. Suppose $k(u)>k(v)$ and write $v=2^{k(v)}v_o$ with $v_o$ odd.
The shift $w=uv_o$ is an odd multiple of $u$ and an even multiple
of $v$. For functions satisfying $F_u(b+u)=-F_u(b)$, the
[sign-flip theorem](analytic/CommonParity.lean) gives

$$
F_u(b+w)F_v(b+w)=-F_u(b)F_v(b),\qquad w\le uv.
$$

No distributional assumptions on primes enter this argument.

## The reading and the two kinds of runs

Use the [same weights and row domain](MIX.md#one-coefficient-for-each-row)
as before. At $N=m^2$ let $L=1+\lfloor\log m\rfloor$, $K=5L-1$,
$Q=15L$, $R=\lfloor\min(K^3,\lfloor\sqrt{Km}\rfloor)/Q\rfloor$,
$U=2QR$ and $S=m(\log m)^2$. Take the two surviving indices
$d<e$ with $1\le d<e\le2R$. Write $A=Qe$, $V=\lfloor N/A\rfloor$
and assume $A\le N+1$. The row error is $\delta_j=\log j-1$ at
prime $j$ and $-1$ otherwise. Put $t_j=\lfloor N/j\rfloor$.

The [merged coefficients](analytic/UpperWeights.lean) $\kappa_u$
combine all sources of the same width in the reading

$$
T(b)=\sum_{j=1}^V W(t_j+b)\,\delta_j,\qquad
W(t)=\sum_{u=1}^U \kappa_u(\lfloor t/u\rfloor\bmod 2).
$$

Let $s_u(t)$ be zero away from multiples of $u$ and
$(-1)^{t/u-1}$ on positive multiples. For a run of length $x$
starting at $b$, define

$$
F_u(b,x)=\kappa_u\sum_{y=1}^{x}\sum_{j=1}^V s_u(t_j+b+y)\,\delta_j.
$$

[Lean checks](analytic/CommonFull.lean) both the sign flip in $b$
and the identity $\sum_u F_u(b,x)=T(b+x)-T(b)$.
The [paired version](analytic/CommonRun.lean) $P_u(b,x)$ retains
only the complete pairs on rows $j>m$. The same sign flip holds
because the pairing rule depends on the quotient position and
width alone. At $b=0$ the run at each width reduces to the
[folded interval](UPPER.md#a-long-wait-reduces-to-part-of-a-single-period)
$I_u(x)$ inside offsets 1 through $u$.

## What is true at a fixed starting point?

For either set of contributions write $g_u$ for its value at the
chosen start and length. Define

$$
G_k=\sum_{k(u)=k}g_u,\qquad
C(g)=\sum_k |G_k|,\qquad E(g)=\sum_k G_k^2.
$$

There are at most $D=1+\lfloor\log_2 U\rfloor$ classes for $U\ge1$.
At every starting point, [grouping](analytic/CommonBlocks.lean) and
[Cauchy–Schwarz](analytic/CommonEnergy.lean) give

$$
\left|\sum_u g_u\right|\le C(g)\le\sum_u |g_u|,\qquad
C(g)^2\le D E(g).
$$

The first two inequalities hold for **any** partition. Merging two
classes can only reduce their total cost. For complete pairs, the
[unmatched contribution](analytic/CommonBound.lean) can be added
with a uniform bound independent of $x$. For the full reading, at
the first reversal $x_\ast$ the leftmost magnitude is exactly
$|T(0)|+|T(x_\ast)|$.

## What the common average proves

Choose a **single random shift** $Z$ by including each integer
$1,\ldots,U^2$ independently with probability one half and adding
the included integers. This is the finite [pair average](analytic/MixMean.lean).
Its support ends at $U^2(U^2+1)/2$. The distribution counts subset
multiplicities. Neither scan samples this distribution.

Hold $x$ fixed. For $g_u=F_u(b+Z,x)$ or $P_u(b+Z,x)$, the
[orthogonality identity](analytic/CommonMean.lean) is

$$
\boxed{\mathbb E\left(\sum_u g_u\right)^2=\mathbb E E(g).}
$$

Expand the square. Each product from distinct classes has a sign
flip $w\le U^2$. Holding all the random choices except the one
at $w$ fixed, the two remaining products cancel. All products
within a class survive the grouping unchanged. Consequently
[the mean squared cost](analytic/CommonEnergy.lean) satisfies

$$
\mathbb E C(g)^2 \le D\,\mathbb E\left(\sum_u g_u\right)^2.
$$

This gives a factor of at most $\sqrt D$ in root mean square.
The average varies the **starting position**. It cannot be applied
as a pointwise comparison at $b=0$, or with a different stopping
time for each starting position.

## A direct test without a reversal

Set $H_u=F_u(0,u)$. Among $u$ consecutive shifts a row hits exactly
one multiple of $u$. Its sign is already determined at the start.
[Lean computes](analytic/CommonRows.lean)

$$
H_u=\kappa_u\sum_{j=1}^V(-1)^{\lfloor t_j/u\rfloor}\,\delta_j.
$$

For the [half-period identity](analytic/CommonHalf.lean), first note
that $F_u(0,x+u)=H_u-F_u(0,x)$. Therefore
$B_u(x)=F_u(0,x)-H_u/2$ flips sign after $u$ steps. Take the
original subset average over widths $1,\ldots,U$. Each $B_u$
has mean zero, as does $T$ by the [original proof](analytic/MixKernel.lean).
Averaging $\sum_u B_u(x)=T(x)-T(0)-\sum_u H_u/2$ gives

$$
\boxed{T(0)=-\tfrac12\sum_{u=1}^U H_u},\qquad
|T(0)|\le \tfrac12 C(H)\le\tfrac12\sqrt{D E(H)}.
$$

Thus each width supplies **one predetermined signed sum**. Neither
the first reversal nor a bound on all possible intervals is required.
The new task is to estimate these sums before the final cancellation
between classes.

There is an exact connection to a common run length as well. Now
keep the start at zero and choose length $X=b+Z$, with $Z$ as in
the orthogonality identity. Then

$$
\mathbb E E\big((F_u(0,X))_u\big)=
\mathbb E[T(X)^2]+\tfrac14 E(H).
$$

Indeed $\sum_u B_u(X)=T(X)$. The centred terms have mean zero and
are orthogonal across classes. Expand each class square after adding
back the half-period constants. [Lean verifies the identity](analytic/CommonCentre.lean).
The second moment on the right still needs an estimate if one wants
to use the identity analytically.

## What the two scans tell us

The upper plots use **complete pairs on the larger rows** $j>m$.
The marked shifts are the first times their width-by-width cost
exceeds $S$. Each row below reports the maximum of the stated
quantity over the 4,096 positive shifts at start zero. The maxima
can occur at different shifts.

| Cost as a fraction of $S$ | $m=69{,}694{,}507$ | $m=87{,}931{,}248$ |
|---|---:|---:|
| One magnitude per width | 236.25% | 196.41% |
| Group by folded length | 38.35% | 28.24% |
| Group by doubling range of width | 45.41% | 32.94% |
| Group by power of two, $C(P)$ | 61.66% | 36.15% |
| Square bound $\sqrt{18 E(P)}$ | 92.85% | 57.92% |
| Magnitude of the signed pairs | 28.79% | 21.17% |
| Square bound plus edges and smaller rows | **93.67%** | **58.74%** |

For the last line, at each shift we add the measured sum of magnitudes
of the accumulated unmatched contributions by width and the magnitude
of the signed change on $j\le m$. This is a finite bound on the **full**
change. The [checker](common_checks.py) tests the inequality with
outward error bounds at all 8,192 offsets. The width-by-width cost
exceeds $S$ at 3,567 and 3,705 of the respective 4,096 shifts.
Crossing $S$ rules out constant one for that particular cost on the
scan. It says nothing conclusive about a general big-O estimate.

Grouping by folded length uses $\min(r,2u-r)$ with $r=x\bmod 2u$.
For $x\le Q$ every active width has length $x$. In particular, at
the two first reversals (3 and 1) this simply recovers the fully
signed sum. The other size grouping uses $\lfloor\log_2(u/Q)\rfloor$.
Both give lower peak costs than grouping by the exact power of two.
The power-of-two classes have the additional general orthogonality
theorem. We do not know an analogous theorem for the other two keys.

The lower plots use **all rows at the starting point**. Each bar is
$-\tfrac12\sum_{k(u)=k}H_u$, divided by $S$. These numbers use the
[direct half-period computation](common-half.csv).

| Starting point | First scan | Second scan |
|---|---:|---:|
| Class bound $C(H)/2$ | 35.020% | 24.343% |
| Square bound $\sqrt{18 E(H)}/2$ | 47.692% | 33.361% |
| Signed $T(0)$ | −0.3807% | +0.0735% |

## What would finish the first group?

For every fixed $\varepsilon>0$ and all sufficiently large $m$,
[shiftedBand_half_classes](analytic/CommonCentre.lean) bounds the
magnitude of the [original first shifted group](SHIFT.md) by

$$
\varepsilon S+\tfrac12 C(H).
$$

So $C(H)=O(S)$ would suffice. A stronger sufficient estimate is
$E(H)=O(S^2/D)$. Neither estimate follows from the averaging theorem.
At these cutoffs $U\le 2K^3$, so even the full list of classes grows
only as $O(1+\log K)$.

The [endpoint test](CLASS.md) now shows that a class containing only
one width forces a necessary estimate on a single prime error at
arbitrarily large heights. A related question is **which classes carry
the largest part of the square sum as the height grows?** The
largest individual bars here
occur at exponents 15 and 11. At high exponents there are fewer
widths, but some have large coefficients. Separating their contribution
from the many smaller exponents would test whether the square bound
is a viable route. The other groups in the [combined estimate](COMBINED.md)
and an independent proof of the Riemann hypothesis remain open.

## Reproduce

~~~sh
for name in scan small half
do
  g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp "common_$name.cpp" -o "/tmp/common-$name"
  "/tmp/common-$name" > "/tmp/common-$name.csv"
done
python3 common_checks.py /tmp/common-scan.csv /tmp/common-small.csv /tmp/common-half.csv
python3 common_figure.py
~~~

Run the scanners sequentially. They use up to 16 threads and several
gigabytes of RAM. The saved [trace](common-trace.csv) contains both
endpoints of every enclosure in billionths. Run `python3 common_checks.py`
without arguments to check the saved data. Add `--write` to the
three-file command to regenerate both tables.

* The [larger-row scanner](common_scan.cpp) reuses the band sieve and
  the [integer logarithm bounds](mix_log.hpp). It rounds each band
  to a multiple of $2^{-30}$ and verifies the entire enclosure lies
  within one unit of that value. At most $\lceil(m-A)/u\rceil$
  hits per offset and one unmatched hit contribute to the respective
  rounding budgets. Tiling the quotients lets consecutive shifts read
  adjacent bands. The output stores all 18 signed class totals.
* The [smaller-row computation](common_small.cpp) uses the original
  boundary coefficients and follows only $j\le m$. Adding this to the
  pairs and the unmatched hits reproduces the differences of the
  earlier [translated readings](mix-trace.csv) within their enclosures.
* The [half-period scanner](common_half.cpp) sums alternating band
  suffixes on $j>m$. On smaller rows it uses the quotient
  $\lfloor\lfloor m^2/u\rfloor/j\rfloor$, visiting rows up to the
  square root of $\lfloor m^2/u\rfloor$ directly and summing intervals
  beyond that point. The signed total is checked against $-2T(0)$.

The finite calculations use shared log enclosures. The [proof
audit](analytic/README.md) uses no scanner output or assumptions
about the observed cancellations.
