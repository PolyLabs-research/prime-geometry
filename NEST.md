# What cancels when we halve the interval?

At denominator $p$ we count primes up to $\lfloor m^2/p\rfloor$.
At $2p$ we count many of the same primes again. A prime that appears
in both counts can disappear when we subtract them. Can these overlaps
explain why the signed totals in the [first shifted group](CLASS.md)
should stay small?

**There is exact cancellation, and there is also a class it cannot
erase.** At every sufficiently large height we can select a class
with just one nonzero width. The common term and at most the last two
depths already contain its entire reading. A uniform bound on that
subtotal would imply the Riemann hypothesis. For the surviving reading
itself we can specify an allowance equivalent to RH. The bound remains open.

[![One width above the common denominator gives one error. Below it the reading uses two errors, with coefficients two and minus one.](figures/nest-class.svg)](NEST-CONVERSE.md)

[Why one class suffices](NEST-CONVERSE.md) · [RH equivalence in Lean](analytic/NestSharp.lean) · [Check the proof](analytic/README.md)

## Why one class matters

Let $E(n)=\theta(n)-n$, where $\theta$ adds $\log q$ once for each
prime $q\le n$. Let $S=m(\log m)^2$. We group widths by their number
of factors of two. The cost is the sum of the magnitudes **after**
adding the signed readings in each class.

For the selected width $u$ and common denominator $A$, put
$y=\lfloor m^2/\min(u,A)\rfloor$ and $V=\lfloor m^2/A\rfloor$.
The selected class contributes a coefficient of order $(\log m)^3$
times

$$
2E(y)-E(V),\qquad V\le y.
$$

**How small does this reading need to be?** [Lean proves](analytic/NestSharp.lean) that

$$
\big|2E(y)-E(V)\big|=O(m\sqrt{\log m})\quad\Longleftrightarrow\quad\mathrm{RH}.
$$

The estimate is required at every sufficiently large integer $m$.
There is a direct way to read it. Give every prime through $V$
weight one and every prime from just above $V$ through $y$ weight
two. Subtract the same weighted interval lengths.

$$
2E(y)-E(V)
=\sum_{q\le V\ \mathrm{prime}}\log q
 +2\sum_{V<q\le y\ \mathrm{prime}}\log q-(2y-V).
$$

The coefficient of the class has been removed. Our original class budget would
impose $O(m/\log m)$ on this very same reading, tighter by a factor
of $(\log m)^{3/2}$.

If the class costs $O(S)$, the error at $y$ is bounded by half
the error magnitude at $V$ plus $O(m/\log m)$. As $m$ increases, the
samples pass every large integer with a small enough overshoot.
Taking a running maximum absorbs the factor of one half.

Lean proves the following statements in [NestConverse](analytic/NestConverse.lean).

* **One reading.** The selected reading with weight $(\log m)^3$
  costs $O(S)$ exactly when $|E(n)|=O(\sqrt{n\log n})$ on the integers.
  This is `nest_one_iff`.
* **All classes.** The proposed half-period bound implies that same
  global estimate and hence RH. This is `nest_one_necessary` followed by
  `nest_one_global` and `nest_class_RH`. We have no converse for all classes.
* **Only the deepest intervals.** Even a uniform bound on the terminal
  cost defined below implies RH if the cut is at or before
  $\lfloor\log_2 R\rfloor$. This is `nest_terminal_RH` for $\theta$.

The global estimate has a smaller logarithmic factor than the
$O(\sqrt n\,(\log n)^2)$ criterion equivalent to RH. These results
identify the strength of the proposed route. They leave the prime
error estimate itself unproved.

## The exact cancellation

Use the [repeated endpoint expansion](REPEAT.md). Set
$L=1+\lfloor\log m\rfloor$, $K=5L-1$, $Q=15L$,
$R=\lfloor\min(K^3,\sqrt{Km})/Q\rfloor$.
Take the first two surviving indices $d<e$ after $R$, and put
$A=Qe$, $U=2QR$. We use $e\le2R$ and $Qe\le(Q+1)d$, both
[eventually true](analytic/FrontInterval.lean).
Write $n_b=\lfloor m^2/b\rfloor$, $x_b=E(n_b)$.

Each integer location $Q\le p\le2Q$ starts a sequence
$p,2p,4p,\ldots$ stopped at $A$. Its multiplier is the jump
$J_p=w_{p-1}-w_p$ in the band weights, extended by zero outside
$[Q,2Q)$. Here $p$ denotes a location and need not be prime.
Put $b_\ell=\min(p2^\ell,A)$. The difference

$$
\Delta_{p,\ell}=x_{b_\ell}-x_{b_{\ell+1}}
$$

is the error on the interval $(n_{b_{\ell+1}},n_{b_\ell}]$.
We call this interval a shell. Shells on one chain are disjoint.
Shells from different starting locations can overlap.

Subtracting $x_A$ from the sample at depth $t$ leaves the sum of
all shell errors from depth $t$ onward. At depth three, a single shell
therefore enters the samples at $p,2p,4p,8p$. In class
$\nu_2(p)+2$ its weights are $+2$ and $-2$ after removing the common
factor $2J_p$. They cancel for every choice of the error function.

![The four weights at depth three add to minus two, minus one, zero and four by class. Below, the common term and final three depths cost less when combined.](figures/nest-shells.svg)

For general depth let $h=\nu_2(p)$ and $c_0=1$, $c_i=2^{i-1}$ for
$i\ge1$. In class $k=h+i$ the sample at depth $i$ gives $+c_i$
and every later sample gives $-c_i$. Summing through $\ell$ gives

$$
W_{h,k,\ell}=
\begin{cases}
c_i(1+i-\ell)&0\le i=k-h\le\ell,\\
0&\text{otherwise}.
\end{cases}
$$

The [missing coefficient](analytic/NestShell.lean) is always at
$\ell=i+1$. The weights [sum to one](analytic/NestMass.lean) and
their absolute values sum to $M_0=1$ or $M_\ell=2^\ell-1$ for $\ell>0$.

## Keep the signs until the end

Let $H_k^*=\sum_{u\le U,\ \nu_2(u)=k}\kappa_u$ be the original total
of the width coefficients in class $k$. Subtract $x_A$ from the
interior samples and keep its coefficient by conservation. With
$Z_{h,\ell}=\sum_{Q\le p\le 2Q,\ \nu_2(p)=h}J_p\Delta_{p,\ell}$,
the [exact endpoint reading](analytic/NestBand.lean) becomes

$$
Y_k=H_k^*x_A+2\sum_{\ell\ge0}\sum_h W_{h,k,\ell}Z_{h,\ell}.
$$

Write $R_j$ for the sum over $k$ of the absolute values of this
expression with only depths $\ell\ge j$ retained. All shells at
$\ell\ge D=\lceil\log_2 e\rceil$ vanish. In Lean the finite sums
use any $T\ge j$ with $2^T\ge A$, allowing trailing zeros.
The [cut inequality](analytic/NestTerminal.lean) gives

$$
R_0=\sum_k |Y_k|\le R_j+2\sum_{\ell<j}M_\ell\sum_h|Z_{h,\ell}|.
$$

If $\sum_h|Z_{h,\ell}|\le B/\sqrt{2^\ell}$ below the cut, the
earlier cost is at most $8B\sqrt{2^j}$. The
[conditional estimate](NEST-BOUNDS.md) describes how signed totals
of neighbouring shells could supply this bound. A
[separate construction](NEST-OBSTRUCTION.md) shows why even strong
size control along each individual chain can leave the entire
$\log K$ loss for artificial errors.

For $t=\lfloor\log_2 R\rfloor$, the selected class vanishes at all
depths below $t$ in the shell sum. Since $R<e\le2R$, the choice
$j=t$ keeps the common term and either one or two possible depths.
This is the [link to the conditional RH theorem](NEST-CONVERSE.md#what-this-means-for-the-terminal-depths).

## Put the higher prime powers back

Instead of counting a prime $q$ only once, add $\log q$ at each
$q,q^2,q^3,\ldots$. This gives $\psi$ and the exact staircase
connection $\psi(n)=\log\operatorname{lcm}(1,\ldots,n)$.
Write $F(n)=\operatorname{lcm}(1,\ldots,n)$ with $F(0)=1$.
On a shell $(a,b]$ the new error is

$$
\log\big(F(b)/F(a)\big)-(b-a).
$$

The [LCM proof](analytic/NestLCM.lean) works even for a shortened
last interval. Since $\lfloor b/2\rfloor\le a$, a prime cannot
contribute two successive powers in one shell. The quotient is
squarefree. Across two adjacent shells any shared prime must be
**2 or 3**, since the combined interval satisfies
$\lfloor b/4\rfloor\le a$.

The extra prime powers contribute $O(\sqrt n)$ per sample.
[Summing the perturbation](analytic/NestShift.lean) with the actual
width coefficients shows that the absolute change in the **full**
class cost is $o(S)$. Consequently the two versions have
[equivalent uniform bounds](analytic/NestPowers.lean). The size of
the change at a finite height or for a subtotal need not be small.

## What the two scans show

Both have $Q=285$ and $D=9$. We measured depths 6, 7 and 8 plus
the common term. All entries are percentages of $S$, without a factor
of one half. Moving right keeps signs through more of the calculation.

| Height $m$ | Error | Separate shells | By $(h,\ell)$ | By class at each depth | Together $R_6$ |
|---:|:---|---:|---:|---:|---:|
| 69,694,507 | $\theta$ | 278.92% | 245.11% | 216.39% | 192.21% |
| 69,694,507 | $\psi$ | 147.35% | 127.83% | 93.85% | 59.08% |
| 87,931,248 | $\theta$ | 251.58% | 208.98% | 180.33% | 164.27% |
| 87,931,248 | $\psi$ | 80.90% | 54.01% | 32.29% | 25.81% |

In both scans the selected class is 17. Its signed $\theta$ endpoint
contribution is $-24.74\%$ and $-24.11\%$ of $S$, respectively, at
every measured cut. The [starting value](CLASS.md#why-the-two-examples-look-small)
uses an extra factor of $-1/2$ and a separate alternating term.

The first three columns of costs charge the common term separately.
Only the final column adds it to the signed shell totals within each
class. **Depths 0 through 5 are excluded throughout.** These two
heights still use the square-root cutoff. The percentages neither
bound the full cost nor establish any trend in height.

## Reproduce

~~~sh
python3 nest_class.py
python3 nest_powers.py
python3 nest_checks.py
python3 nest_figure.py
(cd analytic && ./verify.sh)
~~~

The [class checker](nest_class.py) independently sums the original
band contributions at both scanned heights and at levels 30 through
250. The [sample checker](nest_checks.py) compares the shell
coefficients against the point expansion with earlier samples held
at the cut on each chain. At cut zero it checks the full coefficient
matrix against the previous calculation. The [cost table](nest-costs.csv)
uses outward integer bounds in billionths and includes cuts 7 and 8.
[Higher powers](nest_powers.py) are checked separately against exact
LCM ratios through 1,024.

To rebuild all 1,249 [prime samples](nest-samples.csv), use a C++17
compiler with OpenMP and 128-bit integer support.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp nest_scan.cpp -o /tmp/nest-scan
/tmp/nest-scan > /tmp/nest-samples.csv
python3 nest_checks.py /tmp/nest-samples.csv
~~~
