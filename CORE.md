# Where does the shared square pattern end?

At **111 twos**, three positions line up across all leading candidates.
At **112**, just one remains. At **113**, even that one disappears.
Yet at 113 every group with the same centre still has **seven**
positions in common.

![At height fourteen the common positions disappear at 113 twos. The nine groups at 113 have overlapping seven-position intervals.](figures/core.svg)

The [previous argument](BAND.md) compared the partitions that can
eventually give the longest first return. A partition supplies a list
of offsets. An offset at position $i$ is **aligned** if it equals
$C-i^2$, where $C$ is the centre of that partition. Number positions
from zero. We are comparing the pattern after allowing each candidate
its own centre. The offsets themselves can differ.

## Three precise cutoffs

Write the budget as $b=T_k+r$, with $T_k=k(k+1)/2$ and $0\le r\le k$.
Here $k$ is the largest number of distinct part sizes the budget
allows. The leading candidates are all the partitions with that many
distinct sizes. A row of the [survey](LOSSES.md) has fixed $k$.

**The shared positions are exactly the integers from $r$ to $k-r$.**
That gives $\max(0,k+1-2r)$ positions. Each extra two takes one
position from each end until the intersection is empty.

| What must all candidates share? | Condition | First failure at height 14 |
| :--- | :--- | ---: |
| A position with an aligned neighbour on both sides | $2r+2\le k$ | 112 |
| Two consecutive aligned positions | $2r+1\le k$ | 112 |
| At least one aligned position | $2r\le k$ | 113 |

The **first budget without any shared position** is therefore

$$
\boxed{b=T_k+\lfloor k/2\rfloor+1.}
$$

At odd heights the last two positions disappear together. At even
heights one isolated position remains for one more budget. Every
new row begins with the full staircase again.

The estimates of [the earlier proof](BAND.md#4-finding-enough-primes-for-every-offset)
can run out sooner. Even its narrower test interval
$2r+2\le i\le k-2r-2$ already becomes empty when $4r+4>k$.
That is a limitation of that particular argument. The exact geometric
cutoffs above require no asymptotic constants.

## Why the cutoffs are exact

Start with one copy of each size $k,k-1,\ldots,1$. There are two
ways to spend the extra twos.

* A horizontal cost $a$ adds one to each of the first $a$ sizes.
* A vertical cost $d$ repeats the part of size $d$ once.

Let $h,v$ be the two lists of positive costs, with totals $H,V$
and $H+V=r$. Let $a_*$ and $d_*$ be their largest entries, using
zero for an empty list. Since $a_*+d_*\le r\le k$, the raised sizes
and repeated sizes occupy disjoint ends. The repeated sizes always
exist in the unraised part of the staircase.

Every leading partition arises this way. Subtract the staircase
from its decreasing list of distinct sizes. The result is a
nonincreasing list of nonnegative increments. Each column of those
increments gives one horizontal cost equal to the column height.
Each copy beyond the first contributes its size to the vertical list.
For a repeated size $d$, the horizontal cost is at most $k-d$ because
$H+d\le k$. Thus the size at index $k-d$ is still $d$.
This also gives the inverse construction up to reordering the lists.

The [offset formula](QUASI.md#the-largest-divisor-needed) is
$x_i=2\sum_t\min(t,\lambda_i)-\lambda_i$ over all rows $t$,
where $\lambda_i$ is the distinct size at index $i$ and $\lambda_k=0$.
Set $C=k^2+2V$. For **every** $r\le k$ we obtain

$$
x_i+i^2-C =
\sum_{\substack{a\in h\\a>i}}(2a-1)
-2\sum_{d\in v}\max(0,i+d-k).
$$

Indeed a raise of height $a>i$ adds $a$ to the sum of minima and
one to $\lambda_i$. Shorter raises have no effect at $i$.
A repeat of size $d$ contributes $2\min(d,k-i)$ to the offset.
Subtract its contribution $2d$ to the centre to get the second term.

The two sums can never both be positive at the same position,
since that would require $a+d>k$. So the aligned interval for one
candidate is precisely $[a_*,k-d_*]$.

At fixed $V$, intersecting those intervals gives $[H,k-V]$.
The two single costs $H$ and $V$, omitting zero costs, attain both
endpoints at once. Intersect again over $0\le V\le r$ to get
$[r,k-r]$. The extremes $V=0$ and $V=r$ already force these bounds.

## The groups stay connected longer

At a given $V$ the interval is $[r-V,k-V]$. Every group has
$k-r+1$ aligned positions. Increasing $V$ by one slides this interval
one place to the left. Two groups with vertical totals $V,W$ have

$$
\max(0,k-r+1-|V-W|)
$$

aligned indices in common. Neighbouring groups share $k-r$ of them.
We can therefore pass from group to group by overlapping intervals
until **$r=k$**, the last budget of the row. There each group
retains one position and the groups' guaranteed positions are disjoint.
These statements concern index overlap. Different centres give
different numerical offsets at the same index.

## How much of the square geometry can a single candidate lose?

Allow a new centre and a shift of the square index. Look for a
consecutive stretch with $x_i=B-(i+s)^2$, for some fixed $B$ and
nonnegative integer $s$. Equivalently, its successive drops form
an uninterrupted sequence of consecutive odd numbers.

**Sharp bound.** The minimum over candidates of the length of their
longest such stretch, counting positions, is

$$
\boxed{L(k,r)=\max\left(k+1-r,\left\lceil\frac{2k+3-r}{4}\right\rceil\right).}
$$

In particular every candidate, even at the last budget, retains at
least $\lceil(k+3)/4\rceil$ consecutive square positions somewhere.

At height 14 the last budget is 119. The formula gives five. Take
horizontal costs 6 and 1 and vertical costs 4, 1, 1, 1. The resulting
offsets are

$$
222,\ 220,\ 217,\ 212,\ 205,\ 196,\ 174,\ 161,\ 146,\ 129,\ 110,\ 87,\ 62,\ 35,\ 0.
$$

The five entries $220,217,212,205,196$ are $221-i^2$ for $i=1$ to
$5$. Another run has drops $13,15,17,19$. No run has six positions.

### Lower bound

Write $N=k+1$. Let $a,t$ be the two largest horizontal costs and
$d,e$ the two largest vertical costs, padding with zeros. The difference
of consecutive offsets is

$$
x_i-x_{i+1}=(2i+1)\big(1+\#\{p\in h:p=i+1\}\big)
               +2\#\{j\in v:i+j\ge k\}.
$$

Three runs suffice to bound the longest length $L$.

* From $a$ to $k-d$ the ordinary square pattern gives $N-a-d$ positions.
* From $t$ to $a-1$ there are $a-t$ positions with no internal
  horizontal jump, and the vertical costs cannot reach them.
* From $k-d$ to $k-e$ there are $d-e+1$ positions. The number of
  active repetitions is constant on these steps, shifting the index.

Thus $L\ge N-r$. Also $a+d\ge N-L$, $t\ge a-L$ and $e\ge d+1-L$.
Consequently $r\ge a+d+t+e\ge 2N-4L+1$, proving the other bound.

### A candidate attaining the bound

Let $L$ now be the displayed prediction. Set
$D=N-L$, $d=\min(D,L-1)$, $a=D-d$, $t=\max(0,a-L)$.
Use horizontal costs $a,t$ and vertical cost $d$, ignoring zeros.
Spend the remaining $r-a-t-d$ on repeats of size one.
There is room because $a+t+d=\max(D,2N-4L+1)$ when $D\ge L-1$
and equals $D$ otherwise. Also $t\le L$ since $r\le N-1$
and $2N-4L+1\le r$.

Every positive horizontal cost gives a doubled, hence even, gap.
A run of odd gaps cannot cross it. At the vertical change at
$k-d$, the square index shifts. No run can contain the gaps on both
sides of that change. This leaves lengths bounded by $t$, $a-t$,
$N-a-d$ and $d+1$, each at most $L$. Any extra copies of size one
can only add a change at the last gap. This attains the lower bound.

## What this tells us about the exceptions

The first break occurs at **8** in the row starting at 6, and at
**25** in the row starting at 21. Both budgets keep the full period.
It is the next budget in each row that loses a factor, and 27 loses
one too. The [first survey](losses.csv) and its
[extension](losses-extension.csv) give this comparison.

| Through budget 120 | Full period | Shorter period |
| :--- | ---: | ---: |
| At least one shared position | 64 | 0 |
| No shared position | 53 | 3 |

So losing the last shared position is **insufficient** to explain
the shorter periods. All three known exceptions occur beyond that
boundary, but whether every possible exception must do so remains
open. The [period question](LOSSES.md) asks which candidate can win
when a divisor changes. The surviving intervals give us positions
to compare within a group and between neighbours. A comparison
between neighbours alone cannot establish a win against every group
at the same width.

The [follow-up on overlapping groups](OVERLAP.md) finds a counterexample
at 26. The candidate carrying the extra factor has an aligned position
in common with each rival individually. The winning formula still
loses a factor of three.

## Verification

[SquareCore.lean](lean/SquareCore.lean) proves the exact intervals and
their overlap for the two cost lists. [SquareRun.lean](lean/SquareRun.lean)
proves both bounds on run length. [SquareOffsets.lean](lean/SquareOffsets.lean)
constructs the rows, proves their budget and offset identities, and
transfers the sharp result to the offsets in `longest_guarantee`.
The inverse construction from arbitrary leading partitions above
is a written argument. The new Lean proofs start with the cost lists.

The [finite checks](square_core_checks.py) recover both lists from
each of the 32,003 leading partitions at budgets 1 through 135 and
reconstruct the partition. They check the intervals, overlaps and
sharp lengths using the original offsets, and test the construction
at five further heights. The comparison with saved periods ends at
120. No new periods are inferred from the geometry.

~~~sh
python3 square_core.py 111 112 113 119
python3 square_core_checks.py
python3 core_figure.py
cd lean
lake build
lake env leanchecker --fresh SquareOffsets
~~~
