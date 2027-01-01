# Making several square stretches win together

Give the staircase $k,k-1,\ldots,1$ exactly $k$ more twos.
If $6\mid k$, spend them repeating $k/2,k/3,k/6$. This is the last
budget of the row. No single repeat is close to the whole height.
The [one-stretch proof](DISPLACED.md) gives no answer here.

**This partition can win for all sufficiently large multiples of
six.** The argument below works wherever the cuts fall. We first
compare how many positions follow each square rule. That separates
the partition from distant rivals. We then use individual offsets
to distinguish the few positions where a close rival differs.

## Result and scope

Write $b=k(k+1)/2+r$, $0\le r\le k$. A leading candidate $X$ has
a [list of raises and a list of repeats](CORE.md) of total cost $r$.
Arrange the repeats in decreasing order, padding with zeros.
Fix any positive integer $m$.

**Claim.** There are constants $c_m>0$ and $k_m$ such that for
$k\ge k_m$ and *every* $r$, if

$$
r-\sum_{j=1}^m d_j(X)\le c_m\sqrt k/\log k,
$$

then $X$ can achieve a strictly smaller divisor than every other
leading candidate simultaneously. Here $d_j$ is the size of the
$j$th repeat, counting duplicates. We can even leave the width
residue at **any one prime** free while doing so.

Consequently $X$ is the unique winning partition at infinitely many
widths. Its entire divisor period divides the least period of the
minimum divisor, by the [free-prime argument](DISPLACED.md#5-why-this-forces-period-factors).
The [finite survey](ALL-WINNERS.md) shows why that second conclusion
is stronger. At 26 a candidate wins strictly but its full period is
invisible in the minimum.

The claim includes all candidates made with at most $m$ repeats
and no raises. The cost left over may also be split arbitrarily
between raises and further repeats. For example, at the end of a
row, take **any** two lists costing $s\le c_1\sqrt k/\log k$ in
total and add the repeat $k-s$. Every such choice can win. Even at
the last budget the number of distinct types needed to preserve the
maximum grows without bound.

### Counting winners anywhere in a row

For any $r$ put $s=\min(r,\lfloor c_1\sqrt k/\log k\rfloor)$.
Take **every** pair of lists costing $s$ in total and append one
repeat of size $r-s$ if positive. The largest repeat is at least
$r-s$, so all these candidates qualify. Removing the fixed added
part recovers the original lists, even if it occurs more than once.
Thus the number of winners is at least

$$
\boxed{\sum_{j=0}^s p(j)p(s-j)}
$$

where $p(j)$ counts ordinary integer partitions with $p(0)=1$.
By the [distinct numerator result](ROOTS.md) this also bounds
the number of different polynomials in the eventual formula from
below. Equal scaled monic polynomials would have the same divisor
and numerator.

Even without a partition estimate, take the largest $u$ with
$u(u+1)/2\le s$ and choose
independently whether each cost $1,2,\ldots,u$ is a raise or a
repeat. Fill any shortfall to $s$ with a fixed number of unit
raises. These $2^u$ choices give at least
$2^{\lfloor c k^{1/4}/\sqrt{\log k}\rfloor}$ winners at the
very last budget for some absolute $c>0$.

Near the *start* of a row the
[earlier range proof](RANGE.md) still gives the larger unrestricted
range $r\le k^{0.51}$.

This is a written asymptotic proof awaiting independent review.
There is no numerical starting height. [Lean](lean/CentrePrice.lean)
checks the discrete identities in section 1. The estimates and
the simultaneous choice of residues are outside Lean.

## 1. A price for each centre

Imagine giving every stretch a price per position. For each
candidate add up the prices, aiming for a low total. The tricky
case is when a rival uses a subset of exactly the same square
rules. We want the lengths to matter too.

![At height 60 the same four prices give 320 for repeats 30, 20, 10 and 360 for three copies of 20.](figures/centres.svg)

In the diagram the second candidate spends ten more positions at
price nine, ten fewer at four, ten fewer at one and ten more
at zero. That adds 40. This is a comparison of the geometry.
Section 3 connects this price difference to the divisors.

Constants implicit in estimates may depend on $m$. For a candidate
$Z$ use $H_Z$ for the sum of its raises $h$, and put

$$
W_j(Z)=\sum_{\ell>j}d_\ell(Z),\qquad
t_i(Z)=\#\{\ell:d_\ell(Z)\ge k-i\},\quad 0\le i<k .
$$

The final offset at index $k$ is always zero. We exclude it from
the prices. For $i<k$ the offset and its [canonical centre](DISPLACED.md#1-the-centre-remembers-the-shift)
satisfy

$$
\begin{aligned}
x_i(Z)&=k^2-i^2+\sum_{a\in h,\ a>i}(2a-1)
        +2\sum_\ell\min(d_\ell,k-i),\\
B_i(Z)&=x_i(Z)+(i+t_i)^2
       =(k+t_i)^2+2W_{t_i}(Z)+\sum_{a\in h,\ a>i}(2a-1).
\end{aligned}
$$

The excess above $(k+t_i)^2$ is at most $2k$, so the centre
determines the shift. When $t_i>0$ the last sum vanishes since
$H_Z\le i$. Every repeat $d_\ell$ is active for exactly $d_\ell$
positions. Removing the first $j$ repeats therefore gives

$$
W_j=\sum_{i<k}(t_i-j)_+,\qquad
\#\{i:t_i=j\}=W_{j-1}-2W_j+W_{j+1}\quad(j\ge1).
$$

For the target $X$ define a list of $m+1$ distinct centres and
a price function $w$ by

$$
A_t=(k+t)^2+2W_t(X),\quad w(A_t)=(m-t)^2\quad (0\le t\le m),
\qquad w(B)=M=100(m+1)^4\quad\text{otherwise}.
$$

Some listed centres may have no positions. Put
$P(Z)=\sum_{i<k} w(B_i(Z))$. For a rival $Y$ define

$$
\begin{aligned}
E&=1+H_X+W_m(X), &
z&=\#\{i<k:B_i(Y)\text{ is unlisted}\},\\
\Delta_j&=W_j(Y)-W_j(X), &
L&=E+z+H_Y+\sum_{j=1}^m|\Delta_j|.
\end{aligned}
$$

We need a quantitative separation,

$$
\boxed{P(Y)-P(X)\ \ge\ L-3ME.}
$$

First $X$ has at most $E$ unlisted positions, confined to the first
$H_X$ and last $W_m(X)$. Also $H_Y\le H_X+2z$. Indeed, if
$H_Y>H_X$, the first $H_Y$ positions have shift zero. To match
$A_0$ there, the active raises must contribute $2(H_Y-H_X)>0$.
At least two odd terms are required, so $i<H_Y/2$ and in fact
$2(i+1)\le H_Y$. At most half can match.

Thus $\Delta_0=H_X-H_Y\ge-2z$ and $\Delta_m\ge-E$.
At any $1\le j<m$ with $\Delta_j<0$, every position of $Y$
at shift $j$ is unlisted. The second difference formula gives
$\Delta_{j-1}-2\Delta_j+\Delta_{j+1}\le z$. On each negative run,
$\Delta_j+zj(m-j)/2$ is concave, so its minimum including the
bounding indices is at an endpoint. Consequently

$$
\Delta_j\ge -2z-E-zj(m-j)/2.
$$

The [discrete price identity](lean/CentrePrice.lean) is

$$
(m-t)_+^2=m^2-(2m-1)t+
  2\sum_{j=1}^{m-1}(t-j)_++(t-m)_+ .
$$

Sum over the shifts in each candidate. At unlisted positions
the actual price exceeds this base price by between $M-m^2$ and
$M$. Hence

$$
P(Y)-P(X)\ge(2m-1)(H_Y-H_X)+
  2\sum_{j=1}^{m-1}\Delta_j+\Delta_m+(M-m^2)z-ME.
$$

Replace each $2\Delta_j$ by its lower bound
$|\Delta_j|-3(2z+E+zm^2/8)$ and $\Delta_m$ by
$|\Delta_m|-2E$. The displayed separation follows with room to spare.

For example at $k=60$ the repeats $30,20,10$ give shifts
$0,1,2,3$ at $30,10,10,10$ positions. The prices $9,4,1,0$
give 320. The rival $20,20,20$ uses only the first and last of
those centres. Both are listed, yet its price is 360. Just
penalising unfamiliar centres would miss this comparison.

## 2. Where a rival can differ

Write $x_i=x_i(X)$ and $y_i=x_i(Y)$. Mark the endpoints $0,k$
and the $m$ positions $k-d_j(X)$. For $u\ge1$ write $I(u)$
for the indices within $Cu$ of a mark, with $C$ sufficiently
large depending only on $m$.

* The two raise totals and the two tails $W_m$ are $O(L)$.
  The first $m$ repeat sizes differ pairwise by $O(L)$ since
  $d_j=W_{j-1}-W_j$. The offset formula gives $|x_i-y_i|=O(L)$.
* All changes lie in $I(L)$. Remove intervals of radius $C_0L$
  at the marks, large enough to contain the raised positions,
  the active tails and all displaced repeat boundaries in both
  lists. On each remaining interval the shifts coincide and are
  constant. The target has its listed centre there. If a difference
  persists the whole interval has an unlisted centre in $Y$,
  so has length at most $z$. Enlarge $C_0$ by two to cover these
  intervals and the neighbours of all changes. Nonunit size gaps
  are confined to the raised end.
* Each list splits into $O(\sqrt L)$ intervals of the form
  $B-(i+t)^2$. Apart from the $m$ marked repeats the costs total
  $O(L)$, and $j$ distinct positive costs require at least
  $j(j+1)/2$ units. Intersecting with $I(L)$ preserves this
  bound and the total length there is $O(L)$.

If the target hits only outside $I(L)$ at some prime, those hits
are common at the same indices with unit gaps nearby. At this prime
the rival cannot gain an advantage. The next section explains the
omission rule behind this fact.

## 3. Turning prices into divisor comparisons

Fix a prime $p$ to leave free. Only primes $q\le2b$ matter.
Use the [capped valuations](BAND.md#1-most-of-the-offsets-are-consecutive-squares-from-one-centre)
$v_i=\min(v_q(n-x_i),2\lfloor\log_q(2b)\rfloor)$. A hit means
$v_i>0$. If $g_i=1+\#\{a\in h:a=i+1\}$, the exponent of $q$ in
the divisor is

$$
\sum_{i=0}^k v_i -
\max\left(v_0,\max_{0\le i<k}(v_i+v_{i+1}-v_q(g_i))\right).
$$

The maximum is the best saving from omitting the first entry or
two neighbours with a possible weight penalty. In particular a
rival retaining all target hits at the same positions can save
at most what the target saves on them if the adjacent target
gaps are one. Extra hits can at best pay for themselves.

Call $\log(d_Y(n)/d_X(n))$ the gain. We first arrange a gain of
at least $c L\log k$ for all rivals with $L>T$, where

$$
T=\lfloor\alpha\sqrt k/\log k\rfloor,\qquad
J=\lfloor\beta k/\log k\rfloor,\qquad E\le T/(6M).
$$

Here $c>0$ depends only on $m$. We will reserve some special primes
$q>\eta k$ other than $p$ for section 4. The constant choices and
the cost of those primes are given there. For the moment omit them.
At all other primes except $p$ make the following independent choices,
using uniform higher digits up to the cap. Set

$$
Z=(\log k)^{10},\quad Q=k^{1/20},\quad
\rho=(\log k)^{-3},\quad \lambda=1/(2(m+1)M).
$$

* Up to $Z$ choose uniformly.
* For $Z<q\le Q$, let $\chi_q$ equal $1,-1,0$ on nonzero squares,
  nonsquares and zero modulo $q$ respectively. Give first digit $n$
  probability
  $$
  \frac1q\left(1-\lambda\sum_{t=0}^m
                     (M-w(A_t))\chi_q(A_t-n)\right).
  $$
  These probabilities sum to one and lie between $1/(2q)$ and
  $3/(2q)$.
* For $Q<q\le k+1$, avoid the target offsets within $\rho q$
  positions of any mark, choosing uniformly among the remaining
  digits. Only $O(\rho q)$ digits are excluded, so each remaining
  digit has probability $(1+O(\rho))/q$.
* Above $k+1$ avoid all $k+1$ target offsets. Such primes cannot
  hurt the comparison.

### Simultaneous estimates

For an arc of length $\ell$ let its cost be the sum of the capped
valuations times $\log q$, before any omission. We use the
[single-arc and independent sum estimates](RANGE.md#2-the-initial-cost).
For clarity, at a fixed prime the cost is
$O(\ell\log q/q+\log k)$, by summing the square-root counts
at each power. Thus through $Z$ and at $p$ the cost on an arc
is $O(\ell\log\log k+\log^{11}k)$ regardless of the digits.

On either random range above $Z$ through $k+1$, the expected
cost per prime is $O(\ell\log q/q)$ by the bounded density.
Multiplying the fixed-prime bound by this expectation and summing
bounds the variance by $O((\ell^2/Z+\ell)\log^2 k)$. The maximum
summand is $O((\ell/Z+1)\log k)$. Thus some simultaneous choices
give error from expectation at most

$$
O\big(\ell/\log^3 k+(\sqrt\ell+1)\log^2 k\big)
$$

on **every arc and every subinterval of primes** in either range.
Indeed the exponential bound in the cited argument gives failure
probability below any fixed inverse power of $k$ by enlarging the
constant. There are polynomially many possible endpoints, shifts,
centres and prime cutoffs. Include also every singleton target
offset across *all* random primes, including those through $Z$.
Its mean is $O(\log k)$, maximum summand $O(\log k)$ and variance
$O(\log^2 k)$. Its total cost is therefore $O(\log^2 k)$, even
after adding $p$. This last estimate is used for close rivals.

For $L>T$ the offsets outside $I(L)$ cancel in the sums. Adding
the arc errors inside costs $o(L\log k)$, since there are
$O(\sqrt L)$ arcs of total length $O(L)$ and the sum of their
square roots is $O(L^{3/4})$. The same conclusion holds for the
bound through $Z$ and at $p$, including $O(\log k)$ per omission.
All errors are uniform in the rival and the free residue.

### The gain through Q

On an arc $B-u^2$ of length $\ell$ we have, for odd $q$,

$$
\sum_{u\bmod q}\chi_q(u^2+A_t-B)=
\begin{cases}q-1 & A_t\equiv B\pmod q,\\-1 & \text{otherwise}.\end{cases}
$$

For a nonzero difference, count solutions of
$(v-u)(v+u)=A_t-B$ by choosing the nonzero first factor.
Completing whole blocks of length $q$ in the arc now gives
expected first-level cost

$$
\frac{\ell\log q}{q}\big(1-\lambda(M-w(B))\big)
 +O\big(\ell\log q/q^2+\log q\big)
$$

apart from an extra $O(\ell\log q/q)$ whenever $q$ divides a
nonzero difference $A_t-B$. The leftover block has fewer than $q$
positions. Higher levels contribute $O(\ell\log q/q^2)$ in
expectation. For the extra errors use
$\sum_{q\mid A_t-B,\ q>Z}(\log q)/q=O(\log k/Z)$ when the
difference is nonzero, since it is $O(k^2)$.

Sum over $Z<q\le Q$, excluding $p$. The
[prime estimates](BAND.md#4-finding-enough-primes-for-every-offset)
give total weight $\sum(\log q)/q=(\log k)/20+O(\log\log k)$.
The incomplete blocks cost $O(\sqrt L\, Q)=o(L\log k)$.
Omissions cost at most $O(Q\log k)$ here. On subtracting target
from rival the constant terms cancel. The gain in this range is

$$
\lambda(P(Y)-P(X))\big((\log k)/20+O(\log\log k)\big)+o(L\log k).
$$

Prices cancel outside the marked windows since both centres agree
there. Section 1 gives $P(Y)-P(X)\ge L/2$.

### Why the larger primes do not erase the gain

For $Q<q\le\min(L,k+1)$, the omission terms together cost
$O(\pi(L)\log k)=O(L)$. Compare expectations of the two sums
on $I(L)$. Cancel any common *values*, even at displaced indices.
All values outside are common at the same index and each list is
strictly decreasing, so every uncancelled $y$ is absent from the
entire target.

Relative to uniform digits, target costs increase by at most
$O(\rho\log k)$ per position in expectation over these primes.
For an uncancelled $y$ a loss is possible only when $y$ coincides
modulo $q$ with an avoided target offset. For $D<q\le2D$ all
such target positions lie within $2\rho D$ of the marks, giving
$O(\rho D)$ choices. Each nonzero difference $y-x_i=O(k^2)$
has $O(1)$ prime divisors above $Q$. The lost uniform expectation,
including all higher levels, is at most $O(\rho\log k)$ per
dyadic interval. The sum is $O(\rho\log^2 k)$ per position.
Under uniform digits the two expectations agree. Apply the
simultaneous errors to the original arcs, before this cancellation.
The net loss is $o(L\log k)$.

For $L<q\le\min(CL/\rho,k+1)$ charge only the target positions
in $I(L)$ and the target gap penalties. Indeed, use the rival's
chosen omission in the target. Unchanged retained entries cancel,
and the rival's changed retained entries have nonnegative cost.
The penalties across all primes total at most
$\sum_i\log g_i=O(\sqrt L\log k)$. The expected cost per target
position in this range is $O(\log\log k)$ by summing
$O((\log q)/q)$, and the arc errors still apply.
For $q>CL/\rho$ in the guarded range all target hits are outside
$I(L)$, so there is no loss. In these comparisons $p$ and special
primes were excluded throughout.

This proves the claimed initial gain $c L\log k$ for all $L>T$.

## 4. Close rivals and special primes

Let $L\le T$ and let $s$ be the number of offsets in $Y$ absent
from $X$. A different candidate has $s\ge1$. Indeed decreasing
order recovers the whole list from its set, and the
[step reconstruction](ROOTS.md#recovering-the-remaining-offsets)
then recovers the costs. By the
[neighbourhood comparison](BAND.md#2-the-price-of-beating-candidates-with-the-same-centre)
the loss at all nonspecial primes is at most

$$
O(s\log^2 k+\sqrt T\log k).
$$

Cancel common values. If the rival omits one common entry we can
omit it too, paying at most a gap penalty. Two common neighbours
can be omitted together unless separated in the target by missing
entries. Charge those two neighbours in the latter case. This
charges at most $3s$ fixed target entries in all, each costing
$O(\log^2 k)$ by section 3, plus $\sum_i\log g_i$. Only
$O(\sqrt T)$ target gaps exceed one. For nonspecial primes above
$k+1$ other than $p$ there are no target hits.

### How many new values need attention?

All new offsets occur in $I(T)$, at distance $O(T)$ from the
corresponding target value. This gives $O(T^2)$ possible new
integers $y$ over **all** rivals with $L\le T$.

For $s\le\sqrt T$ also designate the first new value in decreasing
order. At position zero it has $O(T)$ possibilities. At position
$j>0$ its predecessor must be one of the target entries at indices
$j-1$ through $j-1+s$, since at most $s$ target entries have been
skipped. The step from this predecessor is one of

$$
(2j-1)g,\quad g\le1+H_Y/j,\qquad\text{or}\qquad
2j-1+2t,\quad t\le m+W_m(Y)/(k-j+1).
$$

Indeed an active repeat forces the gap to be one and every active
tail repeat costs at least $k-j+1$. Summing the possibilities over
$j\in I(T)$ gives $O(T^{3/2}\log k)$ designated values, using the
two harmonic sums.

Request $\lceil K\log k\rceil$ distinct primes per new value
and $\lceil K\sqrt T\rceil$ more per designated value. The total
demand, without reuse, is

$$
O_K(T^2\log k)=O_K(\alpha^2 k/\log k).
$$

### Supply

Exclude $I(J)$ and two more positions on either side of each
component. On the remainder $S$, every rival with $L\le J$ agrees
with $X$, including the adjacent positions. The remaining pieces
of $X$ form $O(1)$ arcs, since all the small costs and the $m$
boundaries are within the exclusions. Choose one arc $A\subset S$
of length $\ell\gg_m k$. For a requested $y$ put

$$
N_y=\prod_{i\in A}|x_i-y|.
$$

No factor vanishes. On either side of $y$, the distances, ordered
from nearest to furthest, are at least $1$ for the first and
$(j-1)^2$ for the $j$th, by the square gaps. Multiplying the
two factorial bounds gives $\log N_y\ge 2\ell\log k-O_m(k)$.

On the arc $B-u^2$ the valuation at an odd prime $q$ is at most

$$
\frac{2\ell}{q-1}+O(\log k/\log q).
$$

Indeed at level $a$ through the valuation of $B-y$ we count one
class modulo $q^{\lceil a/2\rceil}$. If the valuation is $2e$,
higher levels have at most two classes modulo $q^{a-e}$ by
lifting the unit roots. Their densities sum to at most
$2\sum_{j>e}q^{-j}$ after the first $2\sum_{j=1}^e q^{-j}$.
For odd valuation there are no higher roots. For $B=y$ use the
first rule throughout. There are $O(\log k/\log q)$ levels since
each factor is at most $2b$. At two the four-class bound suffices
for an $O(k)$ charge in log weight.

Thus primes through $\eta k$ contribute at most
$2\ell\log k+2\ell\log\eta+O_m(k)$ by the same prime estimates.
The constant is uniform for fixed small $\eta$ once $k$ is large
enough in terms of $\eta$, since $\pi(\eta k)\log k=O(\eta k)$.
Choose $\eta$ small enough to leave at least $k$ in log weight.
Each larger prime costs $O_{m,\eta}(\log k)$ by the root bound.
There are therefore at least $u k/\log k$ such primes dividing
$N_y$ for some $u>0$ independent of $y$.

Discard $p$ and all primes dividing $y-x_i$ for any $i\notin S$.
This removes $O_m(J)$ choices, since each nonzero distance is
$O(k^2)$ and the primes exceed $\eta k$. Choose $\beta$ small
enough to keep half the supply and then $\alpha$ small enough
for the entire demand to fit within that half. A greedy assignment
works even if all the lists of available primes coincide.

### What these choices achieve

At a prime allocated to $y$ take the local width equal to $y$
modulo the capped power. The periodic gcd can be evaluated at
the formal width $y$ itself. Use the uncapped omission products
here, since capping preserves the valuation of their gcd. Every
target hit is in $S$ and at least one occurs there. No rival with $L\le J$ can improve on the
target's saving from these common hits. A rival containing $y$
must omit that zero factor in every nonzero product. Neither
position of such an omission can be in $S$, since the neighbours
of $S$ also agree and $y$ is absent from $X$. So the rival retains
all the common valuation while the target can save at least one.
The gain is at least $\log q\ge(\log k)/2$.

For $L\le T$ this buys at least $(K/2)s\log^2 k$, plus
$(K/2)\sqrt T\log k$ if $s\le\sqrt T$. Take $K$ large enough to
beat the nonspecial loss. For $T<L\le J$ the initial gain survives
intact. For $L>J$ the target pays at most $O_{m,\eta}(\log k)$ per
special prime since $S$ comprises a bounded number of arcs and
$q>\eta k$. The total $O_{m,K,\eta}(\alpha^2 k)$ is smaller than
$cJ\log k$ on further decreasing $\alpha$.

In order, fix the estimates for $m$, then $K,\eta,\beta,\alpha$,
then $c_m$ small enough for $E\le T/(6M)$ at large $k$. Allocate
the special primes **before** making the independent choices.
All inequalities hold simultaneously for every residue at $p$.
Combine the other coordinates by the Chinese remainder theorem.
This proves the claim.

## 5. A boundary for this method

At $r=k$ take one raise $a$ and one repeat $k-a$, $1\le a<k$.
Every such list has centres

$$
\underbrace{k^2+2k-1,\ldots,k^2+2k-1}_{a\text{ positions}},
\qquad
\underbrace{(k+1)^2,\ldots,(k+1)^2}_{k-a\text{ positions}}.
$$

The total of **any** fixed prices on centres is affine in $a$.
An interior value can never be its unique minimum. This rules out
using this statistic alone to select an arbitrary interior cut.
The candidates can still win at actual widths. Indeed all
these candidates win in the [survey](ALL-WINNERS.md) from height
four through eighteen.

A next test is to distinguish *where* the cut occurs, using the
neighbouring offsets on each side. Can one make the interior
members win against every partition, uniformly as the cut moves
through the middle of a large row?

**Follow-up.** The [mixed case](MIXED.md) gives a positive answer
when the raise and repeat each take at least a fixed positive
fraction of the height. It also covers an intervening stretch
before the last budget of a row.
