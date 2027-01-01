# Can a shifted stretch protect part of the period?

At **117 twos**, no position follows the original square rule in
every candidate. But repeat the part 12 and thirteen of the fifteen
offsets follow a single new rule, $225-(i+1)^2$. The square index
has moved one place. Can we use that shift to make this candidate win?

![At widths leaving remainder ten modulo seventeen, repeating twelve gives no hits. Repeating ten and two gives two hits three positions apart.](figures/displaced.svg)

A hit means the offset and width agree modulo 17. The first stretch
cannot have a hit, because $225-10$ leaves remainder 11, which no
square does. Check 220 and 219 separately. In the other list 180
and 129 both give hits. Even after omitting two neighbours, a
factor of 17 survives in the second divisor. Smaller divisors win.
This is an advantage at one prime. The hard part is getting enough
such advantages to beat **every** other candidate at once.

## What survives

Write $b=T_k+r$ with $T_k=k(k+1)/2$ and $0\le r\le k$. The
[period problem](PERIODS.md) compares the shortest eventual formula
period $R$ with the combined period $U$ of the candidate divisors.
Write $D$ for the least period of the minimum divisor. Then
$D\mid R\mid U$. The [earlier proof](RANGE.md) gives $D=U$ near
the **start** of sufficiently large rows.

**At the other end of a row we can protect individual candidates.**
There are absolute constants $\gamma>0$ and $k_0$ such that for
$k\ge k_0$, any leading candidate $X$ repeating a part $d$ with

$$
0\le k-d\le \gamma\sqrt{k}/\log k
$$

has its entire divisor period dividing $D$. Other repeats and raises
are allowed. The least common multiple of all these periods therefore
divides $R$. The claim is stronger than just finding some width at
which $X$ wins. Given **any** prime $p$, we can fix the width at the
other primes so that $X$ wins strictly for every choice at $p$.

In particular put $c=k-r$ and $N=\lfloor(k+1)/2\rfloor$.
For $0\le c\le\gamma\sqrt{k}/\log k$ and sufficiently large $k$,

$$
\boxed{\operatorname{lcm}(1,\ldots,N)^2
\prod_{\substack{N<p\le 2k-1\\p\ {\rm prime}}}p\quad\mid\quad D.}
$$

This reaches the last three budgets in every sufficiently large row,
including the one with two positions of overlap. **The full-period
conjecture remains open.** We do not know that these candidates carry
every prime power of $U$. The asymptotic proof below awaits independent
review. There is no explicit starting height. The algebra of the
shift is [checked in Lean](lean/Displaced.lean).

## 1. The centre remembers the shift

Use the [two lists of positive costs](CORE.md). A horizontal cost $a$
raises the first $a$ sizes. A vertical cost $d$ repeats size $d$.
The lists $h,v$ have totals $H,V$ with $H+V=r$. At index $0\le i\le k$
count a repeat as active starting at its boundary $k-d$. Put

$$
t_i=\#\{d\in v:i+d\ge k\},\qquad
B_i=x_i+(i+t_i)^2.
$$

Here $x_i$ is the offset, including the final zero. Substitution in
the [offset identity](CORE.md#why-the-cutoffs-are-exact) gives

$$
\boxed{B_i=(k+t_i)^2+
\sum_{a\in h,\ a>i}(2a-1)+2\sum_{d\in v,\ i+d<k}d.}
$$

Each active repeat contributes $2(k-i)$ to the offset. Completing
the square absorbs these terms. The two remaining sums total at
most $2k$, less than the next square gap. Thus

$$
t_i=\lfloor\sqrt{B_i}\rfloor-k.
$$

Equal centres force equal shifts. If the offsets are equal as well,
the indices coincide. This rule concerns the chosen boundary
convention. A vertex can also lie on the preceding arc.

**Even the unordered counts of the centres recover the partition.**
The entries below $(k+1)^2$ form a nonincreasing prefix, since no
repeat is active and the horizontal sum can only decrease. Once a
repeat is active, $H\le i$. The horizontal sum vanishes. At a fixed
shift the active list stays the same, and increasing the shift moves
to a higher square interval. Thus the remaining entries are
nondecreasing. Sort the two groups accordingly. The initial shift
counts copies of $k$, and successive increases at $i$ count copies
of $k-i$. Subtract the square and the inactive term. The drop of
the remaining sum from $i-1$ to $i$, divided by $2i-1$, counts the
horizontal costs equal to $i$. This also handles empty lists.

## 2. Which rivals share a displaced centre?

Let the target have a large repeat $d=k-a$, and let $W$ be the sum
of all remaining repeats. Then $H+W=a-c$ and $W\le a$.
Write $A=(k+1)^2+2W$. At every index from $a$ to $k-a-1$
the target has exactly one active repeat and

$$
x_i=A-(i+1)^2.
$$

For any rival $Y$, a canonical centre can equal $A$ only with
exactly one active repeat and remaining sum $W$. The active repeat
must be its unique largest, say $k-m$. The horizontal total is
$m-c-W$. If the centre $A$ occurs, define $m$ this way. Otherwise
set $m=k+1$. In either case the first $m$ positions have centres
different from $A$. When $m\le k$ the rival agrees with the target
from $\max(a,m)$ through $k-a-1$ whenever this interval is nonempty.

The first $m$ entries split into $O(1+\sqrt m)$ constant-centre
stretches. Before the largest repeat only horizontal cuts occur,
costing at most $m$ in total. If $m=k+1$, use all horizontal and
vertical cuts. There are $O(\sqrt k)$ distinct positive costs since
the first $s$ different ones cost at least $s(s+1)/2$.

We will take two cutoffs

$$
J=\lfloor\beta k/\log k\rfloor,\qquad
M=\lfloor\alpha\sqrt k/\log k\rfloor,\qquad a\le\delta M.
$$

All three constants are positive and small. We specify the order
of choice below. Rounding can be absorbed by decreasing $\gamma$.

## 3. Choose widths to penalise other centres

Fix the prime $p$ that must remain free. Write $[d]_q$ for the
$q$-part of a divisor. All gains below are contributions to
$\log(d_Y/d_X)$. At each prime $q\le2b$ use the
[capped valuations](BAND.md#1-most-of-the-offsets-are-consecutive-squares-from-one-centre)
$w_i=\min(v_q(n-x_i),2\lfloor\log_q(2b)\rfloor)$. The exponent is

$$
\sum_i w_i-\max\left(w_0,\max_i(w_i+w_{i+1}-v_q(g_i))\right)
$$

where $g_i$ is the gap between consecutive distinct sizes. The
same rule applies to $Y$. Each entry costs $O(\log k)$ after
multiplication by $\log q$. Each omission can remove at most two
hits, where a hit has $w_i\ge1$. Larger primes contribute nothing.

Keep 2 and $p$ unrestricted. Reserve a set of special primes
$q>\eta k$ specified in section 4, excluding $2,p$. At all remaining
primes through $2b$ independently choose $n$ uniformly modulo the
capped power subject to $A-n$ being a nonsquare modulo $q$.
This makes the entire displaced middle of $X$ free of hits.
We need three simultaneous properties.

1. At these random primes the total cost over the at most $2a+1$
   exceptional entries of $X$ is $O((a+1)\log k)$.
2. Every individual entry of $X$ costs at most $O(\log^2 k)$ there.
3. For **every** integer $0\le B\le(2k+1)^2$ different from $A$,
   the sum of $(\log q)/q$ on primes
   $k^{1/10}<q\le k^{1/5}$ with $B-n$ a nonzero square is at
   least $\rho\log k$ for some absolute $\rho>0$. The sum
   includes only random primes.

Indeed, conditioning increases each hit probability by at most
three, at every power. Each entry therefore costs $O(\log k)$ in
expectation by the [elementary prime estimates](BAND.md#4-finding-enough-primes-for-every-offset).
Markov's inequality gives the first property with probability at
least $3/4$. For the second, apply the
[independent sum estimate](RANGE.md#2-the-initial-cost) to each
entry. The maximum summand is $O(\log k)$ and the variance is
$O(\log^2 k)$ by bounding the second moment at each prime by its
maximum times its expectation. Take the failure probability below
$k^{-4}$ per entry.

For the third property only $O(1)$ primes in the window divide
$B-A$, since $|B-A|=O(k^2)$. For any other prime in the window
the probability of success is at least $1/4$ for large $k$.
Indeed $y^2-x^2=B-A$ has $q-1$ solutions, counting by $y-x$.
At most two have $x=0$. Thus at least $(q-1)/2$ values of $y$
give $y^2-(B-A)$ nonsquare. Drop zero and pair opposite signs.
There are at least $(q-3)/4$ good values of $A-n$.
The weight in the window is $(1/10)\log k+O(1)$ before exclusions.
Each weight is $O(k^{-1/10}\log k)$, so the variance is
$O(k^{-1/10}\log^2 k)$. The same independent sum estimate gives
an error $o(1)$ with failure probability below $k^{-5}$ per centre.
A union bound proves simultaneous existence. All actual centres
are in the stated range by section 1.

On a stretch of length $L$ with centre $B\ne A$, each successful
prime gives at least $L/q-1$ hits by following one square root.
Sum over the first $m$ entries of $Y$, allowing two omissions per
prime. The resulting lower bound on the rival's log divisor over
the window is

$$
\rho m\log k-O((1+\sqrt m)k^{1/5}),
$$

since $\sum_{q\le x}\log q=O(x)$. The error is $o(m\log k)$
uniformly for $m>M$.

At $2,p$ the common middle entries cancel in the valuation sums.
The omission terms cost $O(\log k)$ each. Charge all exceptional
entries of $X$ at $O((a+1)\log k)$ and the remaining unmatched
part of its displaced middle at $O(m+\log k)$. This last bound
is the [single-arc bound](RANGE.md#2-the-initial-cost) for at most
$m$ consecutive squares at a fixed prime. It works also for
$m=k+1$, with no cancellation. The two unrestricted primes can
coincide, in which case charge them once.

Consequently for $m>M$, before the special primes, the gain is at
least $\rho m\log k/2$ for large $k$ once $\delta$ is sufficiently
small. The estimates are uniform in the free residue at $p$.

## 4. Separate rivals with almost the same stretch

Consider $m\le M$. In the first $M$ steps the gap in the offsets is

$$
(2i+1)g_i+2\,{\bf1}_{i\ge m}
$$

for $Y$, with $a$ in place of $m$ for $X$. Here
$g_i=1+\#\{u\in h:u=i+1\}$ for the respective horizontal list.
If $m\ne a$, take $i=\max(m,a)-1$. For $i\ge1$ the odd number
$2i+1$ cannot divide 2. At $i=0$ the two cut lengths would be 0
and 1. The latter candidate can afford at most one horizontal cost,
too little to offset the extra 2 in the former. Thus equal offset
lists force the same cut length. The upper steps then recover all
horizontal costs. For $1\le j\le M$ the bottom steps at $i=k-j$
equal $2i+1+2\#\{d\in v:d\ge j\}$. These recover all the remaining
repeats, each at most $M$. Since lists are strictly decreasing,
a distinct rival must have at least one offset absent from $X$.

Let $s$ count such offsets, also the number absent in the reverse
direction. At all primes except the special ones the loss is at most

$$
O(s\log^2 k+\sqrt M\log k).
$$

Here are the details. Cancel common entries in the two valuation
sums. A removed entry unique to $Y$ pays for itself. One common
entry can be removed in $X$ as well, and two common neighbours can
be removed together unless separated in $X$ by missing entries.
In that case charge both neighbours of the missing block. Thus
at most $3s$ fixed entries of $X$ need to be charged, by property 2
and the caps at $2,p$. The weight penalty in $X$ is at most
$\sum_i\log g_i=O(\sqrt M\log k)$ over all primes, since only
$O(\sqrt M)$ distinct horizontal costs occur.

There are $O(M^2)$ possible new values in total. For $i<M$,
$A-y_i$ equals $(i+1)^2$ after the large repeat enters. Before
that it equals $2m+1+i^2$ minus the horizontal correction, so
it is positive and at most $m^2+2$. In the last $M$ steps the
offset differs from $(k+1)^2-(i+1)^2$ by a number between 0
and $2W$. All other entries are shared.

When $s\le\sqrt M$, designate the first new value from the top
if one occurs in the first $M$ positions, and otherwise the first
from the bottom. There are only $O(M^{3/2}\log(2M))$ possibilities.
At the very top there are $O(M)$ choices. At the next new position
$i>0$ counted from the top, the predecessor is one of at most
$1+\lfloor\sqrt M\rfloor$ entries of $X$, since the earlier entries
skip at most $s$ values. The step has at most $2(1+M/i)$ choices.
From the bottom, zero is shared and step $j$ has at most $1+M/j$
choices by the repeat budget after excluding the large repeat.
Summing proves the count.

Allocate $\lceil K\log k\rceil$ different special primes per possible
new value, plus $\lceil K\sqrt M\rceil$ more per possible designated
value, with $K$ a sufficiently large absolute constant. This asks
for $O_K(M^2\log k)$ primes in total.

### Supply of special primes

Reserve the interval $I=[J+1,k-J-1]$ with a guard at each end
outside $I$. Every rival with $m\le J$ agrees with $X$ throughout
$I$ and both guards. The size gaps inside $I$ are one. For a
possible new offset $y$ put $t=A-y$ and

$$
P_y=\prod_{i\in I}|(i+1)^2-t|.
$$

All distances are nonzero. For an upper entry $t\le M^2+2$.
For a lower entry $t\ge(k-M+1)^2$ since additional active repeats
only reduce the extrapolated offset. Hence the factors are at least
$\min(i,k-i)^2/4$ for large $k$. By summing logarithms,

$$
\log P_y\ge 2k\log k-O(k).
$$

Removing $O(J)$ indices costs only $O(k)$ uniformly for $\beta\le1$.
As in the [prime supply argument](BAND.md#4-finding-enough-primes-for-every-offset),
at any prime $q$ remove one factor of maximal valuation, say with
square index $z$. The other valuations are bounded by those of
$|j^2-z^2|$ for the remaining square indices $j$. The product over
$0\le j\le k+1$, $j\ne z$, divides $(2k+2)!$ by the
[staircase calculation](LOSSES.md#the-cost-of-the-changing-prime).
The removed factor costs at most $\log(2b)$. Thus the contribution
from $q\le\eta k$ is at most

$$
2(k+1)\sum_{q\le\eta k}\frac{\log q}{q-1}
+\pi(\eta k)\log(2b)
\le 2k\log k+2k\log\eta+O(k).
$$

The implied constant can be uniform for fixed $0<\eta<1/8$ once
$k$ is sufficiently large in terms of $\eta$. Fix $\eta$ small
enough to leave at least $k$ in log weight. Each larger prime
occurs at only $O_\eta(1)$ indices by counting roots modulo $q$.
Consequently each $y$ has at least $u k/\log k$ different
available primes for a fixed $u>0$. Exclude $p$ and all primes
dividing some $y-x_i$ with $i$ outside $I$. This costs $O(J)$
primes, since each nonzero distance is at most $2b$. Choose
$\beta$ sufficiently small to keep half the supply. Then choose
$\alpha$ sufficiently small to make the total allocation smaller
than the remaining supply for each possible $y$. Greedy assignment
works with no reuse of primes.

### What the special primes buy

At a prime allocated to $y$ set the local width to $y$. The gcd
formula can be evaluated there even if the width is too small for
the walk, by periodicity. Only entries in $I$ hit in $X$, at least
one by construction. Write $S$ for their total valuation and $F$
for the largest adjacent sum within $I$. Then $F\ge1$ and the
target exponent is $S-F$. Any rival with $m\le J$ must retain at
least $S-F$ of this same valuation. If it contains $y$, every
nonzero product must omit the zero factor at $y$. Neither guard
equals $y$, so this omission leaves all of $I$. The rival exponent
is then at least $S$.

Thus the special primes never hurt for $m\le J$. When $m\le M$,
the $s$ new offsets give at least $(K/2)s\log^2 k$ in gain.
For $s\le\sqrt M$ the designated value adds at least
$(K/2)\sqrt M\log k$. Choose $K$ large enough to beat the loss
in section 4, including when $s>\sqrt M$.

For $m>J$ each special prime costs the target $O_\eta(\log k)$
by the same root count inside $I$. Together they cost at most
$O_{K,\eta}(\alpha^2 k)$. By further decreasing $\alpha$ this
is strictly less than the gain $\rho m\log k/2$ from section 3.

For clarity, fix the absolute random estimates and $K$ first,
then $\eta,\beta,\alpha$ in that order and finally $\delta$.
The special primes are allocated before making the random choices.
All comparisons are now strict for every residue at $p$.

## 5. Why this forces period factors

Take any eventual period $T$ of the minimum and fix $p$. Combine
the choices at the other primes by the Chinese remainder theorem.
On this progression the minimum always equals $d_X$. If the
$p$-part of $d_X$ has least period $p^e$, let $L$ be the product
of the capped moduli at primes other than $p$. Shifting by $LT$
preserves the progression and eventually the minimum. Every residue
at $p$ occurs arbitrarily late on the progression since $p\nmid L$.
So $LT$ preserves the entire local table and $p^e\mid T$.
Repeat for each prime. This proves the candidate assertion.

For the explicit lower bound take $X$ with the single repeat
$k-c$ and no horizontal costs. Write $A=(k+1)^2$. The distances
$A-x_i$ are $2c+1+i^2$ for $i<c$ and $(i+1)^2$ thereafter.
The first group has values at most $c^2+2$.

* For $p\le N$, let $P=p^s$ be the largest power at most $N$.
  For large $k$ we have $P>2c+2$. Otherwise $N<pP\le(2c+2)^2$,
  impossible in the stated range. Compare $A-n$ equal to zero
  and $(p-1)P^2/p$ modulo $P^2$. The two choices agree modulo
  $P^2/p$. The former hits square indices $P$ and $2P$, which
  are nonadjacent. The latter has odd valuation $2s-1$ and exceeds
  $c^2+2$ as a least nonnegative residue, so it hits no entry at
  this level. In moving to the latter choice no valuation increases,
  and every product keeps at least one strict decrease. This forces
  $p^{2s}$ in the period.
* For $N<p\le2k-1$ the square indices $(p-3)/2,(p+3)/2$
  lie in $[c+1,k+1]$ for large $k$ and give the same square
  modulo $p$. They are three places apart. At most
  $(p+1)/2+c<p$ residues occur, so there is also a choice with no
  hits. This forces $p$ in the period.

The first comparison uses the fact that any period of the local
table is divisible by its least period, a power of $p$. If this
power divided $P^2/p$, the two choices would have equal values.
This proves the displayed lower bound.

## 6. A finite test of how much geometry is enough

For each prime take all candidates supplying its full exponent in
$U$. Keep the longest square stretch available among them. The
minimum of these lengths across primes is the **largest cutoff**
we can impose on stretch length while preserving $U$. This follows
by taking the least common multiple one prime at a time. A stretch
here can use any fixed nonnegative shift, including zero, just as
in [the sharp run bound](CORE.md). In particular its endpoints may
straddle the canonical assignment of a vertex.

Across **all 190 budgets**, keeping candidates with a stretch of
at least $\lfloor(k+1)/2\rfloor$ positions preserves the combined
period. Two tests show where the details matter.

* **Allow shifts.** Requiring the same length with zero shift misses
  a factor of 11 at **19 twos**. Allowing shifts raises the largest
  possible cutoff at 19, 25, 98, 99, 113 and 129.
* **Round down.** At 64 and 65 there are eleven positions. Exactly
  two candidates per budget supply $3^7$. Each has a longest run of
  five. Requiring six leaves only $3^6$ at that prime.

This is a finite claim about the combined period. Restricting the
candidate list can change the winner. Even the three published
exceptions pass the combined-period test.

### A shift that matters to the winner

At 19 the only candidate supplying $11^2$ is $5+4+4+3+2+1$.
Its offsets are $33,32,27,20,11,0$. Its longest unshifted run has
two positions. The last five entries are exactly $36-(i+1)^2$ for
$i=1,\ldots,5$. Discard this candidate and the remaining divisors
have combined period with just one factor of 11.

![At 19 twos, the candidate with the five shifted positions wins with divisor 1,980 and then loses to a divisor of 2,640.](figures/displaced-19.svg)

The [published witness](losses.csv) takes $U=166786103592108000$
and $n=39818072000957250$. The shift by $U/11$ changes what wins.

| Width | Winning partition | Minimum divisor | Divisor of the candidate repeating 4 |
| :--- | :--- | ---: | ---: |
| $n$ | $5+4+4+3+2+1$ | 1,980 | 1,980 |
| $n+U/11$ | $6+4+3+2+2+1+1$ | 2,640 | 21,780 |

[Lean checks both strict minima](lean/DisplacedExample.lean)
directly from the gcd products on the twenty cost-list pairs.
The calculation of $U$ and the unique source of $11^2$ are separate
Python checks. This example also illustrates the limits of the
asymptotic theorem. At this small height the winning candidate
changes between the two widths.

### Where the large-repeat family falls short

As a separate finite experiment, take a repeat strictly larger
than $k/2$. This is a much wider selection than the asymptotic
hypothesis. The columns count primes at which this selection
supplies the full exponent of $U$.

| Budget | Selected candidates | All candidates | Primes covered | Primes in $U$ |
| ---: | ---: | ---: | ---: | ---: |
| 117 | 38 | 1,165 | 39 | 47 |
| 187 | 139 | 5,822 | 62 | 71 |
| 188 | 249 | 8,470 | 64 | 71 |
| 189 | 434 | 12,230 | 65 | 72 |

At 187 the shortfall is one power each at $5,7,17,37,53,59,61,233,257$.
Adding all candidates built from horizontal and vertical costs of
one or two supplies eight of these nine missing powers. The last
one is $5^5$. A natural next question is whether the rounded-down
half-length test for $U$ holds in every row and what protects the
corresponding changes in the minimum.

**Follow-up.** The [half-length investigation](HALF.md) verifies
the cutoff through 702 budgets and reduces the general question
to extra powers at odd primes at most the staircase height.
The [subsequent search](CUTOFF.md) finds the first loss at
44,404 twos, where the combined period loses a factor of three.

## Reproducing the results

The [geometry checks](displaced_checks.py) reconstruct all 113,209
candidates from the centre counts. They compare individual periods
of the 4,064 candidates with a repeat above half height with the
published winner periods. Only the candidate at budget 9 with
$h=[1],v=[2]$ loses a factor in that comparison, namely 7.
For the 36 budgets with $7\le k\le18$ and $c=0,1,2$ the explicit
bound divides the single-repeat period, which divides $R$.
These checks do not determine an asymptotic starting height.

The [survey script](displaced_survey.py) reconstructs the combined
periods from the individual local tables before testing the
thresholds against [the results](displaced.csv). The columns
for unshifted loss and the ratio of combined to winning period are
multiplicative factors. The two final columns list missing primes
before and after adding candidates using only costs of one or two.

~~~sh
python3 displaced_checks.py
python3 displaced_survey.py --jobs 4
python3 displaced_figure.py
cd lean
lake build
lake env leanchecker --fresh DisplacedExample
~~~

The [Lean guide](lean/README.md) separates the formal results from
the written argument and the finite survey.
