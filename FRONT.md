# What happens before the second copy arrives?

The [smaller-rows construction](SHIFT.md) replaces the first group
of prime intervals by signed copies at smaller heights. Where two
copies use the same row they can cancel. At the very top of the
replacement only one copy reaches the rows. **Can we deal with
that exposed interval separately?**

For all sufficiently large heights, every row in this interval has
**exactly the same coefficient**. We can read its signed sum from
two endpoint values. When the overlap level is a multiple of five
the coefficient is zero. In all cases we can replace the interval
using only rows below it, with a total error negligible compared
with $m(\log m)^2$.

The error estimate controls the cost of the substitution. A uniform
bound on the isolated sum itself remains open, as does the
[combined unpaired bound](COMBINED.md).

![The second copy enters 285 quotients after the first in both examples. The first band lasts 285 and 320 quotients respectively.](figures/front-interval.svg)

## Two intervals we can check directly

For each row $j$ the prime log error increases by $\log j-1$ if $j$
is prime and by $-1$ otherwise. A fixed weight on consecutive rows
turns their sum into that weight times the difference between the
prime logarithms in the interval and its length.

| | First example | Larger weight |
|---|---:|---:|
| Square root $m$ | 69,694,507 | 87,931,248 |
| First row | 59,591,759,367 | 84,515,542,164 |
| Last row | 59,800,853,259 | 84,779,653,232 |
| Rows | 209,093,893 | 264,111,069 |
| Primes | 8,426,304 | 10,497,615 |
| Weight | −1 | −32 |
| Signed sum, rounded | +15,925.73 | −877,473.91 |
| Sum of individual sizes, rounded | 401,319,252 | 16,232,138,530 |

These are the first integer $m\ge2$ meeting the spacing condition
below in the shifted first group with absolute weight at least 1
and at least 32 respectively. Other ways for a coefficient to stay
constant can occur earlier. Both examples have $L=19$, $Q=285$.
The second gives a signed magnitude around **0.00298%** of
$m(\log m)^2$. Taking absolute values row by row costs about
**55.17%**. These are two finite computations on part of one group.

## The spacing condition

Put $N=m^2$, $L=1+\lfloor\log m\rfloor$, $K=5L-1$ and $Q=15L$.
Use natural logarithms. The first group starts at quotient $Q$.
Its shift depth is

$$
P=\min(K^3,\lfloor\sqrt{Km}\rfloor),\qquad R=\lfloor P/Q\rfloor.
$$

Use the [same removal coefficients](SHIFT.md#what-changes-in-the-test)
$a_r$ and depth weights $b_R(s)$. Write $d<e$ for the first two
indices after $R$ with nonzero depth weights. These indices refer
to the copies, regardless of whether their starting band has zero
weight.

For a row $j$, put $t=\lfloor N/j\rfloor$. Copy $d$ reads band
$\lfloor t/d\rfloor$. Its first band runs from $Qd$ up to, but
excluding, $(Q+1)d$. Copy $e$ enters at $Qe$. So if

$$
\boxed{Q(e-d)\le d,}
$$

copy $d$ stays on its very first band for the whole interval
$Qd\le t<Qe$. All other copies contribute zero there.
This [exact finite test](analytic/FrontBand.lean) also works
when equality holds, as it does in the first example.

Let $E(x)=\theta(x)-x$ at integer $x$, where $\theta$ sums natural
logarithms of primes. Write $U=\lfloor N/(Qd)\rfloor$ and
$V=\lfloor N/(Qe)\rfloor$. The isolated rows are $V<j\le U$.
Their signed sum is

$$
F(N)=-b_R(d)w_Q\,[E(U)-E(V)].
$$

The open endpoint at $V$ matters. That row can already see the next
copy. In the examples the first pair is $(285,286)$ at depth 284,
then $(320,321)$ at depth 319.

## Why the second copy arrives in time

The following proof works for all sufficiently large $m$. The
threshold in this argument is very conservative. The finite examples
use the spacing test directly.

1. [Eventually](analytic/ShiftLimit.lean) $P=K^3$.
   Then $4L^2\le R\le9L^2$. Set $h=\lfloor L/4\rfloor$.
   [Lean proves](analytic/FrontRange.lean) that $Qh\le R$ and
   $R+h\le(4L)^2$. We need two surviving indices in $(R,R+h]$.
2. Exclude multiples of each prime square $p^2$ with $p\le4L$.
   Each prime excludes at most $h/p^2+1$ positions. The sum of
   reciprocal prime squares is [at most three quarters](analytic/FrontSum.lean).
   Keep $1/4$ for 2 and telescope $1/((n-1)n)$ for $n\ge3$.
   Thus at least $h/4-\pi(4L)$ positions survive, where $\pi$
   counts primes. The elementary Chebyshev estimate gives
   $\pi(4L)=o(L)$, so [at least two survive](analytic/FrontSieve.lean)
   eventually.
3. For $R<s\le 2R$ every proper divisor of $s$ is at most $R$.
   Hence $b_R(s)=-a_s$. Every squarefree index here survives.
   Even indices can survive without being squarefree, so the two
   witnesses only give [upper bounds on the actual indices](analytic/FrontPair.lean).
4. Consequently $Q(e-d)\le Qh\le R<d$. The [eventual theorem](analytic/FrontInterval.lean)
   gives the spacing condition and the exact identity
   $F(N)=a_d a_{5L}\,[E(U)-E(V)]$, since the first band has
   weight $w_Q=a_{5L}$.

Two arithmetic details help interpret the coefficient. For odd $u$
we have $a_{2^v u}=2^{\max(v-1,0)}\mu(u)$, where $\mu$ is the
Möbius function. If $5\mid L$, the odd part of $5L$ contains $25$,
so [the entire interval contributes zero](analytic/FrontWeight.lean).
Also, when $P=K^3$, the [depth formula](analytic/FrontParity.lean)
gives

$$
R=\left\lceil\frac{25L^2-15L}{3}\right\rceil.
$$

This is always even. The first candidate $R+1$ therefore has
coefficient $b_R(R+1)$ of magnitude at most one. It can vanish,
in which case the actual first survivor can have a larger coefficient.

## Move the whole interval below its lower endpoint

Freeze $m,Q,d,e$ and the coefficient $c=a_d a_{5L}$.
For a variable input height $n$, put

$$
F(n)=c\,[E(\lfloor n/(Qd)\rfloor)-E(\lfloor n/(Qe)\rfloor)].
$$

Use the replacement

$$
G(N)=\sum_{s=2}^{N}(-1)^s F(\lfloor N/s\rfloor).
$$

Since $e\le2R<2d$, even the half-height copy stops at or below
$V$. The rest of the shifted group already lies there.
[Lean verifies](analytic/FrontCopies.lean) that changing the error
table arbitrarily above $V$ leaves the entire new group reading unchanged.

For the alternating transform
$\mathcal A E(x)=\sum_{s=1}^{x}(-1)^{s-1}E(\lfloor x/s\rfloor)$,
successive integer divisions give the exact difference

$$
F(N)-G(N)=c\,(\mathcal A E(U)-\mathcal A E(V)).
$$

The [unconditional estimate](analytic/ShiftAlt.lean)
$|\mathcal A E(x)|\le C\sqrt{x}$ applies to both endpoints.
Set $t=Qd$. The pointwise bound $|a_s|\le s$ gives $|c|\le t/3$.
Since $t\le2QR\le2K^3$ and $2L\le K$, we have $tL\le K^4$.
Hence $K\le15\log m$ yields the [price of the replacement](analytic/FrontPrice.lean)

$$
|F(N)-G(N)|\sqrt L
\le \frac{2C}{3}m\sqrt{tL}
\le 150 C m(\log m)^2.
$$

In particular, [the final theorem](analytic/FrontBound.lean)
says that for every $\varepsilon>0$, at all sufficiently large
$m$ the first shifted group can be read using only rows through
$V$ with error at most $\varepsilon m(\log m)^2$.
This further reduction concerns the **first group**. Other groups
may still need rows above $V$.

## The remaining question

The replacement $G$ and the unchanged part of this group now use
the same range of rows. At quotient $t$ the new coefficient added
by $G$ is

$$
c\sum_{\substack{s\ge2\\Qds\le t<Qes}}(-1)^s.
$$

The eligible indices $s$ form one consecutive interval. Its signs
sum to $-1$, $0$ or $1$, even when many copies reach the same row.
The [next study](MIX.md) combines this coefficient with the existing
weights through $V$. It proves that shifting the combined weights
must reverse any nonzero signed sum within an explicit distance.
The size of the signed change at that reversal remains open.

## Reproduce

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv front_scan.cpp -o /tmp/front-scan
/tmp/front-scan > /tmp/front.csv
python3 front_checks.py /tmp/front.csv
python3 front_figure.py
~~~

The [scanner](front_scan.cpp) sieves just the two intervals in
blocks. It bounds logarithms with integer arithmetic and rounds
the totals outwards. The [checker](front_checks.py) enumerates
the possible levels and depths in order. At fixed level, depth
is nondecreasing in $m$, so only the first height at each depth
needs checking. Rational Taylor bounds locate the level boundaries.
A separate odd-only sieve checks the counts and a floating-point
sum checks the enclosures. The [CSV](front-examples.csv) stores
logarithms, costs and ratios in billionths. Add <code>--write</code>
to regenerate it. The [Lean audit](analytic/README.md) uses
none of this data.
