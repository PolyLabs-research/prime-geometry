# The first loss at the half-length cutoff

**At 44,404 twos the half-length rule loses a factor of three.**
Only one candidate needs the full power $3^{15}$. Its longest
stretch of consecutive squares lasts 147 positions. The cutoff
asks for 149. Lowering it to 148 still loses the factor.

![Two lists have the same distances to the marked pair. The gap on the right changes from 545 to 543.](figures/cutoff.svg)

Both rows have the same two distances, 59,049 and 58,806. Look one
place to the right of the third entry. In the second row its
neighbour now lies 543 away. Since three divides 543, omitting them
together saves an extra factor of three. That changes the period.

| Budget | Cutoff | Best run among candidates carrying the missing power | Combined period ratio $U/U_L$ |
|---:|---:|---:|---:|
| 1 through 44,403 | Half, rounded down | At least the cutoff for every required power | 1 |
| 44,404 | 149 | 147 | 3 |
| 293,445 | 383 | 382 | 5 |

The two failures have direct proofs below. Locating the first failure and
checking the other primes use a finite computation, building on
[the earlier bounds](HALF.md). We did not survey the intervening
budgets after 44,404. These results concern the least common multiple
of the individual divisor periods. Whether the *winning* formula
reveals that period is [a separate question](RANGE.md).

## 1. How a triple forces a power

Write $b=k(k+1)/2+r$ with $0≤r≤k$. A candidate is a partition
with $k$ distinct sizes, specified by [two cost lists](CORE.md)
$h,v$ of total cost $r$. A cost $a$ in $h$ raises the first $a$
sizes and $d$ in $v$ repeats size $d$. The offsets are

$$
x_i=k^2-i^2+\sum_{a>i}(2a-1)+2\sum_d\min(d,k-i),\qquad 0≤i≤k.
$$

A run has $x_i=B-(i+t)^2$ on consecutive indices for a fixed
nonnegative integer shift $t$. The full combined period is $U$.
For $U_L$ keep candidates with a run of at least
$L=\lfloor(k+1)/2\rfloor$ positions.

Fix a prime $p$ and put $K=k^2+2r$, $F=\lfloor\log_p K\rfloor$.
Write $\nu(x)=v_p(x)$ for the exponent of $p$ in a positive integer $x$.
A step from $j$ to $j+1$ has size $g_j c_j$, where

$$
g_j=1+\#\{a=j+1\},\qquad
t_j=\#\{d≥k-j\},\qquad c_j=2(j+t_j)+1.
$$

For $i$ away from the two endpoints take $m,n$ to be the valuations
of the two distances from $x_i$ to those endpoints. Put $G=\nu(g_j)$
and let $A_i$ be the largest valuation of the multipliers $c$ on
the steps incident to $i$. The score is

$$
T=m+n-G-A_i.
$$

By [the local period rule](HALF.md#2-the-exact-extra-exponent-at-one-prime),
a period exponent above $F$ requires a score at least that large.
A score of at least $F+2$ forces at least that exponent. At $F+1$
one must also check for occupied lifts.

Write $M=\max(m,n)$ and $s=\nu(c_j)$. The smaller valuation is at
most $G+s$ since a common power divides the step. Thus

$$
T≤M+\min(M,s)-A_i,\qquad M≤F.
$$

Also $g_j c_j≤2k-1+2r$. Each raise at $j+1$ adds $2j+1$ to
the step, and each active repeat adds two. The budget excludes
having both at once. These bounds leave very few possible steps.

## 2. Why precisely one candidate supplies the fifteenth power

Take $k=297$, $r=151$, $K=88511$, $p=3$ and $F=10$. For $T≥15$
we need $243\mid c_j$. The only possible multipliers are 243 and
729. Since $t_j(297-j)≤151$, the possibilities for $(j,t_j)$ are
$(121,0)$, $(295,69)$ and $(296,68)$.

### The step at 121

Here $s=5$, so $M=10$ and $A_i=0$. The distance to one endpoint
$b'$ must be $3^{10}=59049$, since two such distances exceed $K$.
The remote index must be larger. The correction to the square
distance is between 0 and 302, so

$$
59049+(b')^2-302≤i^2≤59049+(b')^2.
$$

Endpoint 122 leaves no square. Endpoint 121 gives $i=271$ and
a correction of 249. The exact equation is

$$
\sum_{121<a≤271}(2a-1)+2\sum_{d>26}(d-26)=249.
$$

The odd total forces one raise of at least 122. Two would exceed
the budget. At most 29 units remain for repeats. Any repeat larger
than 26 makes $c_{270}=543$, which is divisible by three.
Without a repeat of at least 26 we have $c_{271}=543$ instead.
Consequently the repeat must be exactly 26. The odd term must
be 249, leaving precisely $h=[125]$, $v=[26]$.

### The two steps near the end

For $c_j=729$ the larger distance valuation must be at least 9.
A later remote index is too close, so $i<j$. For endpoint $b'$
write the distance as $(b')^2-i^2+Z$. The $t_j$ repeats already
spend $t_j(297-j)$ and contribute $2t_j(b'-j)$. Thus

$$
2t_j(b'-j)≤Z≤302-2t_j(297-b').
$$

Checking divisibility by $3^9=19683$ gives the entire table.
The [Lean calculation](lean/FirstCutoff.lean) checks these short ranges
by reducing the correction modulo 19,683.

| Endpoint | Allowed $Z$, combining the steps | Possible $(i,Z)$ |
|---:|---:|---|
| 295 | 0–26 | none |
| 296 | 0–166 | (95, 141), (220, 150) |
| 297 | 136–302 | none |

At most 83 units remain after paying for the repeats. A correction
at index 95 must therefore be even. At index 220, any repeat
of size at least 77 would contribute at least $2(296-220)=152$.
So $c_{220}=441$ and $A_{220}≥1$. The distance here is
$296^2-220^2+150=39366=2\cdot3^9$, and the other distance has
valuation 6 because the step is 729. The score is at most 14.
This exhausts the alternatives.

### What the cutoff removes

For $h=[125]$, $v=[26]$ the two valuations are 10 and 5, with
$g_{121}=1$ and incident multipliers 541 and 545 at index 271.
The score is 15. The doubled step before index 125 splits the
list, and the index shift changes at 271. The longest possible
runs in the three pieces have lengths 125, 147 and 27. The last
two runs share an endpoint.

For $h=[125,1,1]$, $v=[24]$ the ordinary run from 125 to 273
has length 149. Both distances are unchanged and $A_{271}=1$,
giving score 14. Thus $v_3(U)=15$ and $v_3(U_L)=14$.

As a direct check, [the original polynomial gcd](quasi.py) gives
the following exponents. Every width exceeds the largest offset.

| Costs | $x_{271}$ | $x_{271}+3^{13}$ | $x_{271}+3^{14}$ | $x_{271}+3^{15}$ |
|---|---:|---:|---:|---:|
| $[125],[26]$ | 14,820 | 299 | 300 | 301 |
| $[125,1,1],[24]$ | 14,816 | 278 | 279 | 279 |

The three rightmost columns report the exponent in the **divisor**.
The period exponent records how far the changes continue.

## 3. A second loss with all three offsets unchanged

At $k=765$, $r=450$, $K=586125$, $p=5$, $F=8$ every step is
smaller than $5^5$. Hence $T≤8+4=12$. Equality requires distance
$5^8=390625$ to one endpoint, $G=A_i=0$, and $625\mid c_j$.
The cost constraint leaves $(j,t_j)=(312,0),(763,174),(764,173)$.

* At the last two steps the correction bounds from section 2
  give no index for endpoint 763. For 764 the only possibility
  is $i=440$, with odd correction 529. No raise can reach it.
  For 765 we need $i=442$. No repeat can exceed 278 because
  there are at least 173 of them. So $c_{442}=885$, a multiple
  of five.
* At step 312 the square bounds leave only endpoint 312 and
  $i=698$. The correction is 765. Without any repeat larger
  than 67 the previous multiplier would be 1395, divisible by
  five. Odd parity requires a raise of at least 313. For this
  raise and one repeat larger than 67, the correction is at most
  $2\cdot450-1-2\cdot67=765$. Equality spends the entire budget
  on those two costs.

The complete set is therefore

$$
h=[a],\quad v=[450-a],\qquad 313≤a≤382.
$$

All 70 work. The multipliers at the remote index are 1397 and
1399. At step 312 the size gap is two for $a=313$ and one
otherwise, giving distance valuations 8 and 4 throughout.
The three run lengths are $a,316,451-a$, all below 383.

Changing $a$ from 382 to 383 keeps **all three offsets**
$(488780,488155,98155)$ at indices $(312,313,698)$. The
preceding multiplier at 698 falls from 1397 to 1395 and the
score falls to 11. The first run now passes. This proves
$v_5(U)=12$ and $v_5(U_L)=11$.

[Cutoff.lean](lean/Cutoff.lean) checks the score bound, the
classification over arbitrary positive cost lists, the short
arcs and the boundary examples. The link from scores to local
periods is the written argument in [HALF.md](HALF.md).

## 4. Verifying that 44,404 is the first loss

The [original enumeration](half.csv) settles heights through 36.
For larger heights [HALF.md](HALF.md) covers every power except
the excesses at odd primes $p≤k$. Skip $r≤k+1-L$, where the
ordinary run already guarantees that every candidate passes.

[The verifier](cutoff_search.py) covers the remaining surpluses
through budget 44,403. It also checks the other primes at the
two examples. Its method is to bound every possible discarded
score from above and to verify sufficient retained scores directly.
It can leave a prime unresolved. Only the two primes proved in
sections 2 and 3 were unresolved in this computation.

### Which distances must be considered?

Fix $k,p$ and an interval of surpluses with the same $F$. Let
$r$ denote its current upper end. For a target score $T>F$, try
each odd multiple $c<4k$ of $p$ and write $s=\nu(c)$. If $T$
is possible, one of the two distances $D$ has valuation
$M≥\max(\lceil T/2\rceil,T-s)$ by section 1. Try all such
multiples within the bounds below, including both choices of
endpoint $b'$. Set $t=t_j$, $z=k-j$. We need

$$
j+t=(c-1)/2,\qquad tz≤r.
$$

Step zero can be skipped. Its multiplier is one unless the
entire budget is a repeat of size $k$, already a single arc.
For each remaining step and endpoint, subtract the mandatory
contribution to get a correction $C$.

| Direction | $D-C$ | Range |
|---|---|---|
| $i<j$ | $(b')^2-i^2+2t(b'-j)$ | $0≤C≤2(r-tz)$ |
| $i>j+1$ | $(i+t)^2-(b'+t)^2$ | $0≤C≤2(r-tz)$ |

These inequalities invert by taking integer square roots. For
every resulting index the permitted remote penalty is
$A_i≤M+\min(M,s)-T$.

### Bounding the cost of a possible source

Write $C=2(H+W)-n$, with $n$ contributing raises, sum $H$, and
$W$ the contribution from repeats after removing the compulsory
part and dividing by two. Enumerate $n$ with the parity of $C$.
The sum $H+W=(C+n)/2$ is fixed. For each feasible count, balancing
an integer sum means using entries on either side of its average.

* **Before the step**, $i<j$. The raises are in $(i,b']$, or
  $(i,j]$ if $t>0$ since a repeat of size $z$ excludes a raise
  at $j+1$. Each of the $t$ repeats contributes
  $\min(d-z,j-i)$ to $W$. Hence $W$ lies between 0 and
  $t(j-i)$, further restricted by the allowed sum $H$.
  If $n>0$, no repeat reaches $i$. If $n=0$, put $q=j-i$
  and count $f$ repeats contributing the full $q$. We must have
  $fq≤W≤fq+(t-f)(q-1)$. There are $f$ repeats at step $i$,
  and each one also reaching step $i-1$ costs at least one
  more unit. Try $f$ and use the smallest such additional count
  compatible with the penalty bound. At index zero there is no
  previous step.
* **After the step**, $i>j+1$. The raises are in $(b',i]$ and
  are impossible if $t>0$. Put $y=k-i$. Count the $m'$ repeats
  strictly between $y$ and $z$. Each adds $d-y$ to $W$, giving
  $m'≤W≤m'(i-j-1)$. The total cost is at least
  $tz+H+W+m'y$. At step $i-1$ the repeat count is $t+m'$.
  If the multiplier at $i$ with this same count violates the
  penalty bound, a repeat of size $y$ is necessary. Charge at
  least one such repeat in that case. At $i=k$ there is no
  following step.

For each possibility the verifier makes trial lists at the lower
cost, using the extremes of the feasible interval for $W$ and
balancing the sums. They need not reproduce the source. The crucial
property is that **each possible source has at least one trial
of no greater cost**. Failure of a trial leaves that cost flagged
unless covered by another successful construction. When $i=0$,
$j=k-1$ and $t>0$, every cost contributes and no repeat can extend
past index zero. The cost for each count is then exact, so a
witness at that one surplus suffices.

### What makes a trial a certificate?

The verifier recalculates both distances, $g_j$, $A_i$ and the
score on the actual trial. A successful trial of cost $a$ must
cover the entire interval from $a$ to $r$. Add unit raises if
$i>0$, or unit repeats when $i,j<k-1$. These additions preserve
the score. Check the ordinary run, the interval before the largest
raise and the interval after the largest repeat. Removing unit
fillers can only extend these guaranteed runs.

For a score of $F+1$ we also require an empty lift modulo
$p^{F+1}$. Either $(p-1)p^F>K$ or we count all interior offsets
congruent to $x_i$ modulo $p^F$, allowing two more for both ends.
Interior differences are unchanged by the fillers. If this upper
count is less than $p$, an empty lift is guaranteed.

Work downwards from $2F$ to $F+1$. At each target a successful
interval can be removed from the upper end. At that point all
higher targets there have already been excluded or covered.
For the remaining interval, any unaccounted trial whose minimum
cost is affordable triggers an unresolved result. Otherwise
proceed to the next target. This is why the verifier can certify
equality without finding either period in full.

### Replay

Run from the repository root with assertions enabled.

~~~sh
python3 half_checks.py --full --jobs 8
python3 cutoff_search.py --audit
python3 cutoff_figure.py
cd lean
lake build
lake env leanchecker --fresh FirstCutoff
lake env leanchecker --fresh Cutoff
~~~

The search also checks the necessary filters against 14,607
triples obtained from actual partitions through height 13, omitting
step zero. The audit rebuilds each retained witness at each covered
surplus from the successive gaps. It reads the longest run and
compares divisor valuations under shifts by multiples of
$p^{T-1}$. The [figure script](cutoff_figure.py) independently
evaluates full integer gcds for the four examples.
[FirstCutoff.lean](lean/FirstCutoff.lean) checks the two endpoint
calculations in section 2, the actual offsets, their valuations and
the run bounds. The finite search and the general period
deductions are outside Lean.

## What should a replacement test keep?

At 44,404 any length threshold of 148 or higher fails. At 293,445
even matching the three offsets exactly misses a change in a
neighbouring multiplier. A natural next question is whether one
can select a small family of cost lists by preserving the two
distances **and** the saving at the remote index, checking occupied
lifts separately for one extra power.

**Follow-up.** [Keeping marked offsets and neighbouring savings](SPARSE.md)
gives a sufficient rule for every budget. Fifteen distinct cost
types suffice, counting raises and repeats separately.
