# How soon does the whole sum change sign?

We moved one [exposed interval](FRONT.md) down into a region where
many copies of prime intervals overlap. The new copies can help or
hurt. If two copies give a row opposite weights they can cancel. If
they agree they make each other stronger. **What happens when we
combine all the weights before adding the prime errors?**

In both examples the relocated term reduced the magnitude of the
signed sum, even though it *increased* the cost of taking absolute
values row by row. There is also a general result. Keep every prime
row fixed and slide the combined weights along the quotient axis.
[Lean proves](analytic/MixTranslate.lean) that a nonzero sum must
reverse sign within an explicit distance. The proof works for any
table of row values.

![In the two scans the first opposite sign occurs at shifts 3 and 1. Later shifts can give much larger values.](figures/mix-reversals.svg)

This gives a way to bound the starting value. Measure the signed
change up to the first reversal. It covers the entire starting
magnitude, plus any overshoot. We can express this change using only
the intervals that cross a boundary. A uniform estimate on their
signed total remains open.

## What the two scans show

At height $N=m^2$ a prime row $j$ contributes $\log j-1$ and every
other row contributes $-1$, before weighting. Let $A$ be the sum
from the unchanged part of the [first shifted group](SHIFT.md).
Let $G$ be the replacement for its exposed interval. Both read
the same range $1\le j\le V$. Write $T(0)=A+G$.

| Quantity | $m=69{,}694{,}507$ | $m=87{,}931{,}248$ |
|---|---:|---:|
| Rows through $V$ | 59,591,759,366 | 84,515,542,163 |
| Primes | 2,507,586,203 | 3,504,724,916 |
| Rows where both weights have the same sign | 719,831,687 | 911,074,578 |
| Rows where the weights fully cancel | 21,581 | 13,766 |
| Unchanged part $A$ | −86,554,884 | +22,535,467 |
| Relocated term $G$ | +15,552 | −923,229 |
| Combined sum $T(0)$ | −86,539,331 | +21,612,237 |
| First strictly opposite sign $x_{\ast}$ | 3 | 1 |
| $T(x_{\ast})$ | +75,015,429 | −169,135,026 |
| $\lvert T(x_{\ast})-T(0)\rvert$ as a fraction of $m(\log m)^2$ | 0.711% | 0.648% |

The signed values show the midpoint of each enclosure rounded
to the nearest integer. Each enclosure has width below 0.03.
The [full table](mix-examples.csv) distinguishes partial cancellation,
reversals of individual weights and rows reached by just one source.
Among rows where both weights are nonzero, the two signs agree about
59.6% and 58.5% of the time. After combining the weights, the sum of
absolute row contributions is still about **16 million** and
**104 million** times the magnitude of the signed total respectively.

The [two traces](mix-trace.csv) follow every integer shift from 0
to 4,096. The first example changes sign 67 times, the second 55.
In the second example the first step already overshoots
zero by nearly eight times the starting magnitude. A quick reversal
can still be costly. These are the two examples selected by the
[earlier spacing test](FRONT.md#two-intervals-we-can-check-directly),
before checking for reversals.

## One coefficient for each row

Let $L=1+\lfloor\log m\rfloor$, $K=5L-1$, $Q=15L$ and
$R=\lfloor\min(K^3,\lfloor\sqrt{Km}\rfloor)/Q\rfloor$.
Use the [removal coefficients](SHIFT.md#what-changes-in-the-test)
$a_i$, depth weights $b_R$ and band weights $w_q$ from the original
group. Let $d<e$ be the first surviving indices after $R$.
As in the [relocation proof](FRONT.md), assume $R\ge1$,
$e\le2R$ and $Qe\le(Q+1)d$. These hold eventually and in both scans.

Put $c=a_d a_{5L}$, $V=\lfloor N/(Qe)\rfloor$,
$E(j)=\theta(j)-j$ and $\Delta E_j=E(j)-E(j-1)$.
At row $j$, the quotient $t=\lfloor N/j\rfloor$ tells us which
intervals contain $j$. For a width $u$ define the block pattern

$$
P_u(t)=\lfloor t/u\rfloor\bmod 2.
$$

It alternates between $u$ zeros and $u$ ones. For example $P_3$
starts with $000111000111$. This is the only pattern we need.

* For the unchanged part, the first $n$ depth weights sum to
  $\sum_{i\le R}a_iP_i(n)$. Each $i$ contributes alternating signs
  at its multiples, so complete pairs vanish.
  [Subtract the two band endpoints](analytic/MixOld.lean) to obtain
  the first line below.
* For the new copies, the relevant indices are the integers
  $\lfloor t/(Qe)\rfloor<s\le\lfloor t/(Qd)\rfloor$.
  [Alternating their signs](analytic/MixNew.lean) gives the second line.

$$
\begin{aligned}
W_A(t)&=-\sum_{q=Q}^{2Q-1}w_q
          \sum_{i=1}^R a_i\big[P_{qi}(t)-P_{(q+1)i}(t)\big],\\
W_G(t)&=c\big[P_{Qe}(t)-P_{Qd}(t)\big],\\
W(t)&=W_A(t)+W_G(t).
\end{aligned}
$$

[Lean checks](analytic/MixRows.lean) that the combined sum is exactly
the following expression at $x=0$.

$$
T(x)=\sum_{j=1}^{V}W(\lfloor N/j\rfloor+x)\,\Delta E_j.
$$

Increasing $x$ moves the weights only. The set of rows, their prime
errors, $m$ and all the original coefficients stay fixed.

## Two kinds of cancellation

**Consecutive quotients.** The partial sums of $2P_u-1$ descend
from zero to $-u$ and rise back to zero. On any integer interval
the sum therefore has magnitude at most $u$. Taking the difference of two centred sums
and dividing by two gives

$$
\left|\sum_{t=l}^{h-1}(P_u(t)-P_v(t))\right|\le (u+v)/2.
$$

Consequently the sum of $W$ over any consecutive quotient interval
has a bound independent of its length. [Lean gives the explicit
bound](analytic/MixCost.lean) by charging each weighted difference
its coefficient magnitude times $(u+v)/2$. In the prime sum, some
quotients correspond to many rows and others to none. Their prime
errors also vary. This estimate alone does not bound $T(0)$.

**A simultaneous average.** Let $U=2QR$. Every width in $W$ is at
most $U$. For each $u=1,\ldots,U$, independently choose either
zero or $u$ with equal probability. Let $X$ be the sum of the choices.
For a fixed $P_u$, hold all choices except the one at $u$ fixed.
The two remaining arguments differ by $u$, so exactly one has value
one. Its average is $1/2$. This works for every width using the
same distribution, so every parity difference averages to zero.

For example, to cancel $P_2-P_3$ we can use the four shifts
$0,2,3,5$ with equal weights. Pair the first two shifts and the
last two for $P_2$. For $P_3$, pair $0$ with $3$ and $2$ with $5$.
Both patterns give two ones, wherever we start.

Thus [the exact finite average](analytic/MixKernel.lean) satisfies
$\mathbb E[T(x+X)]=0$ for **every** starting offset $x$. Each of
the $2^U$ subsets gets equal weight, so a shift can appear more than once.

The empty subset has positive weight. If $T(0)\ne0$, some shift
must therefore have strictly opposite sign. The first such shift
satisfies

$$
1\le x_{\ast}\le H=\frac{U(U+1)}2
  =QR(2QR+1)\le K^3(2K^3+1).
$$

The last inequality uses $QR\le K^3$. Set $x_{\ast}=0$ if $T(0)=0$.
For the two examples the proven distance limits $H$ are 13,102,648,140
and 16,531,165,365. The observed shifts are much shorter.

## What actually changes before the reversal?

At boundary $y\ge1$, put $J(y)=W(y)-W(y-1)$. A block $P_u$
contributes a jump only when $u$ divides $y$. Its jump there is
$(-1)^{y/u-1}$. We can combine all the jumps at a common boundary
before looking at the prime errors.

Row $j$ crosses $y$ precisely when $t<y\le t+x$. Keeping the original
cutoff $t\ge Qe$ gives the row interval

$$
\left(\left\lfloor\frac{N}{y}\right\rfloor,
       \left\lfloor\frac{N}{\max(Qe,y-x)}\right\rfloor\right].
$$

[Lean sums in the other order](analytic/MixBoundary.lean) to obtain

$$
\begin{aligned}
D(x)&=T(x)-T(0)\\
&=\sum_{y=Qe+1}^{N+x} J(y)
\left[
  E\left(\left\lfloor\frac{N}{\max(Qe,y-x)}\right\rfloor\right)
 -E\left(\left\lfloor\frac{N}{y}\right\rfloor\right)
\right].
\end{aligned}
$$

At the first reversal, $|D(x_{\ast})|=|T(0)|+|T(x_{\ast})|$. Combining this
with the [relocation estimate](analytic/FrontBound.lean) gives the
following result for the original shifted first group $H_Q$.
For every $\varepsilon>0$, at all sufficiently large $m$,

$$
\boxed{|H_Q|\le\varepsilon\,m(\log m)^2+|D(x_{\ast})|.}
$$

**The next question is whether the signed boundary sum at this first
reversal is $O(m(\log m)^2)$.** We need to control both the distance
to the reversal and the effect of the last jump, or estimate their
combined contribution directly. In the first scan $T(x)$ is positive
at every integer from 1,954 through 4,096. A short wait from the
original offset does not imply a short wait from every offset.

The [next study](REVERSAL.md) bounds every single step on the first
$m$ rows, including the final step regardless of the reversal time.
It identifies the remaining sum on larger rows and measures its cost
in both examples.

Even an affirmative answer for this group would leave the other
groups in the [unpaired bound](COMBINED.md) to handle. This result
does not prove the Riemann hypothesis.

## Reproduce the examples

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp mix_scan.cpp -o /tmp/mix-scan
/tmp/mix-scan /tmp/mix-trace.csv > /tmp/mix.csv
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv mix_control.cpp -o /tmp/mix-control
/tmp/mix-control --signed > /tmp/mix-control.txt
python3 mix_checks.py /tmp/mix.csv /tmp/mix-trace.csv /tmp/mix-control.txt
python3 mix_figure.py
~~~

The [scanner](mix_scan.cpp) sieves the rows in blocks. It computes
the combined weights directly at shifts 0, 1, 2, 3, 16, 256 and
4,096. Separately it accumulates signed jumps at each offset for
the complete traces. For the largest quotients it visits multiples
of the block widths directly. Both methods use the same row errors.
The two scans together visit 144,107,301,529 rows, counting the
two heights separately.

The scan encloses natural logarithms using integer arithmetic at
scale $2^{58}$, with an error of at most 150 units per prime.
The traces use a common error allowance from the uniform bound on
the weight magnitude. CSV endpoints for sums and costs are rounded
outwards in billionths. Counts and coefficient totals are integers.

The [control](mix_control.cpp) independently counts primes and rows
with nonzero copy weight. Its optional floating-point estimate of
$G$ checks the integer enclosures. The [checker](mix_checks.py)
also verifies the examples against the earlier search, checks
the sign intervals, and compares each directly evaluated shift
with the trace. Pass <code>--write</code> to the checker to refresh
both tables. The [Lean proofs](analytic/README.md) use no scan data.
