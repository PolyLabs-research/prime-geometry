# A single level of the nested intervals can keep the logarithmic loss

Take the signed error on each shell between consecutive nested intervals.
Suppose we could bound its magnitude by the square root of the shell
length. How much would this save?

**The full logarithmic loss is still possible.** Even the sum of the
normalized magnitudes along each chain can be at most one and the
class cost can still have order $\sqrt A\log K$ in the normalization
below. The example uses one cumulative function for all the chains.
Its large contributions come from different starting points at the
**same** number of doublings.

This is a paper proof about what follows from shell estimates. The
constructed function is artificial. Whether the actual prime errors
behave this way remains open.

## A strong shell condition

Use the [merged coefficients](REPEAT.md) $D_{k,b}$ and the
[large-height regime](REPEAT-BOUNDS.md). Put $N=m^2$,
$n_b=\lfloor N/b\rfloor$ and $V=n_A$. For a real function $F$ on the
nonnegative integers use the samples $x_b=F(n_b)/m$. The division by
$m$ makes the square root of the sample length correspond to the
earlier envelope $1/\sqrt b$.

Require $F(0)=F(V)=0$ and $|F(n+1)-F(n)|\le1$ for every $n$.
In particular, the cumulative function $n+F(n)$ is nondecreasing,
and discrepancies on adjacent intervals add exactly. Impose the
following condition at this height. For every decreasing sequence
of integers $N\ge y_0>y_1>\cdots>y_\ell=V$ with
$2y_{i+1}\le y_i$ for all steps **except the final step**, require

$$
\sum_{i=0}^{\ell-1}
\frac{|F(y_i)-F(y_{i+1})|}{\sqrt{y_i-y_{i+1}}}\le1. \tag{1}
$$

This includes every chain $n_p,n_{2p},n_{4p},\ldots$ stopped strictly
above $V$ and completed by $V$. The last shell can be arbitrarily
short. Condition (1) also permits skipped levels or a single interval
ending at $V$.

**Claim.** For every sufficiently large $m$, the supremum over these
functions satisfies

$$
\sup_F \sum_k\left|\sum_{b=Q}^{A}D_{k,b}\frac{F(n_b)}m\right|
\asymp \sqrt A\log K.
$$

Indeed, taking just the interval from $V$ to $n_b$ in (1) gives
$|x_b|\le\sqrt{n_b-V}/m\le1/\sqrt b$ for $b<A$. Since $x_A=0$,
the [interior upper bound](REPEAT-BOUNDS.md#upper-bounds) applies.
The rest of the proof gives the matching lower bound.

## Put every chosen denominator at one depth

Choose the largest integer $t$ with $4Q2^t\le A$, and let $B=Q2^t$.
Since $A/Q=e$ grows without bound, $t\ge1$ eventually. Then

$$
A/8 < B\le A/4,\qquad B<p2^t<2B\le A/2\quad(Q<p<2Q).
$$

For each of these strict interior locations $p$, set $b=p2^t$.
No other location in $[Q,2Q]$ can reach this $b$ by doubling.
With $G_b=\sum_k(-1)^k D_{k,b}$, the
[alternating class calculation](analytic/RepeatWitness.lean) gives

$$
|G_b|\ge 2^t|J_p|,\qquad
\frac{|G_b|}{\sqrt b}\ge \sqrt{A/8}\,\frac{|J_p|}{p}.
$$

Here $J_p$ is the jump in the band weight. The
[interior jump count](REPEAT-BOUNDS.md#a-lower-bound-with-one-shared-sign-per-denominator)
gives $\sum_{Q<p<2Q}|J_p|/p\gg\log K$. Only this count and the
alternating calculation are needed from that lower bound. Choosing
one common $t$ keeps all these contributions comfortably away from $A$.

Assign
$x_b=\operatorname{sgn}(G_b)/(8\sqrt b)$ at the chosen denominators,
and zero at all other integers $1\le b\le A$. The sum of absolute
class totals dominates the signed sum with class signs $(-1)^k$,
which is

$$
\sum_b G_bx_b
=\frac18\sum_{Q<p<2Q}\frac{|G_{p2^t}|}{\sqrt{p2^t}}
\gg \sqrt A\log K.
$$

## Realize the signs with one cumulative function

Prescribe $F(n_b)=m x_b$ at every sample. Interpolate linearly between
successive prescribed points, take the values at integer arguments,
and extend by zero outside $[V,N]$. These prescriptions are compatible.
Indeed the smallest gap between successive sample arguments is at least
$N/A^2-1$, and this exceeds $m$ eventually since $A\asymp(\log m)^3$.
The prescribed values have magnitude at most $m/8$, so each unit
increment has magnitude less than one.

At every sample, $|F(n_b)|\le\sqrt{n_b}/4$ since $N/b<n_b+1$
and $n_b\ge1$. The same bound holds between samples by concavity of
the square root. All nonzero values lie strictly inside

$$
n_{2B}<n<n_B,\qquad n_{2B}\ge2V,\qquad n_B\le2n_{2B}+1.
$$

The first assertion uses the zero values at both $B$ and $2B$.
The other two follow from $2B\le A/2$ and the floor operations.
Any two positive integer arguments inside this open interval have
ratio strictly less than two. Consequently a chain in (1) encounters
at most one nonzero value, say at $y$. At most two shells meet it.
The preceding shell, when present, has length at least $y$. The next
shell has length at least $y/2$, even if it ends at $V$, because
$y>2V$. Thus the entire left side of (1) is bounded by

$$
\frac{|F(y)|}{\sqrt y}+\frac{|F(y)|}{\sqrt{y/2}}
\le\frac{1+\sqrt2}{4}<1.
$$

This proves the claim. It includes the last truncated shell, and no
large total can come from accumulating many errors along one chain.

## Scope

The construction also satisfies
$|F(u)-F(v)|\le\sqrt{u-v}$ for *all* $0\le 2v\le u$ by the global
bound $|F(n)|\le\sqrt n/4$. For a single function on infinitely many
scales, choose successively larger heights with $V_{j+1}>N_j+1$
and put the corresponding constructions on their disjoint intervals
$[V_j,N_j]$. The increment bound and global square-root bound persist,
as do (1) and the lower bound at each selected height.

Condition (1) is imposed at the height being tested. The argument
leaves room for estimates coupling truncated shells at different
heights. It also leaves room for control of differences between
nearby locations $p$ and $p'$ at a fixed depth, where the two
endpoint arguments can be much closer than a factor of two.
