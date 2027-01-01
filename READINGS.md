# How many readings identify a partition?

At **324 twos**, start with the staircase $24,23,\ldots,1$.
Spend 12 more twos on three raises and the last 12 on three
repeats. Try two ways of doing this.

* Use sizes 2, 4 and 6 for both lists. Identifying this partition
  among the 94,235 leading candidates takes **seven** readings.
* Use size 4 three times for each list. Now it takes **four**.

![At 324 twos the two targets have the same cost totals. Seven readings are necessary with sizes 2, 4 and 6. Four suffice and are necessary with sizes 4, 4 and 4.](figures/readings.svg)

A reading compares the offset at one chosen position with the
number at the same position in a proposed target. Any difference
rules out that rival. The positions can depend on the target.
The example above holds the budget, the number of operations of
each kind and their separate totals fixed. Only the distribution
of costs has changed.

The [two-raise, two-repeat result](PAIRED.md) suggested a general
rule. If there are $h$ raises and $v$ repeats, should we always
need $h+v+1$ readings?

## What we proved

**With at least one repeat, $h+v+1$ is a sharp worst-case bound.**
Some targets need far fewer readings. With no repeats the sharp
bound is $h$. Both statements allow rivals with any numbers of
raises and repeats.

Write the budget as $m=k(k+1)/2+r$, $0\le r\le k$. The two
[positive cost lists](CORE.md) are $H$ for raises and $V$ for
repeats, of lengths $h,v$ and total cost $r$. Order within a
list does not matter. A raise of size $a$ increases the largest
$a$ distinct sizes by one. A repeat adds an extra copy of the
specified size.

Let $\mu_k(H,V)$ be the least number of positions that distinguish
the target from every other leading partition at this budget.
The [main Lean file](lean/Readings.lean) proves the following.

| Conditions | Result |
|---|---|
| Every target with $v>0$ | $\mu_k(H,V)\le h+v+1$ |
| Every target with $v=0$ | $\mu_k(H,V)\le h$ |
| Within **each** list all costs are at least 2 and consecutive sorted costs differ by at least 2 | Equality in the applicable bound |
| $h,v\ge2$ and all costs on both sides equal the same $a\ge2$ | $\mu_k(H,V)=4$ |
| $h,v\ge2$ and all costs are 1 | $\mu_k(H,V)=2$ |

We call the condition in the third row **separation**. A raise
may have exactly the same size as a repeat. Empty lists satisfy
the condition automatically. The empty target needs zero readings.

For any $h+v>0$ and **every** surplus in the range

$$
h(h+1)+v(v+1)\le r\le k,
$$

the bound is actually attained at that budget. Use the two lists
$2,4,\ldots,2h$ and $2,4,\ldots,2v$. If there is surplus left,
add it to the largest entry in one nonempty list. Conversely
the $j$th smallest entry of a separated list is at least $2j$.
This gives the precise threshold for fitting separated lists.
Other targets can attain the bound earlier.

### How far apart can the answers be?

Choose $n\ge2$ and $k\ge 2n(n+1)$. Put the same list on both
sides, either $2,4,\ldots,2n$ or $n$ copies of $n+1$. Each
list has length $n$ and costs $n(n+1)$. The first target needs
$2n+1$ readings and the second needs four. Their difference
$2n-3$ grows without bound. In Lean, see
[theorems same_budget and example_324](lean/Readings.lean).

## 1. How to choose the readings

The offset list $x_0,\ldots,x_k$ supplies the constants in the
factors $N-x_i$ at pair count $N$. The terminal zero is shared.
The [offset identity](lean/SquareOffsets.lean) gives

$$
x_i+i^2-k^2 =
\sum_{a\in H,\ a>i}(2a-1) + 2\sum_{d\in V}\min(d,k-i).
$$

All sums include multiplicities. Thus a raise contributes until
its size is reached. A repeat contributes twice its size, capped
at twice the distance from the end. The proof uses these two
features at opposite ends of the list.

### Recover the raises

Suppose first that $v>0$. Use at most $h+1$ positions.

* For $h=0$, read position zero. In general
  $k^2+2r-x_0=h$, so this rules out all raises.
* For $h=1$ with size $a$, read $a-1$ and $a$. The defect
  $k^2+2r-x_i-i^2$ at $a-1$ is one. In a rival this defect
  equals the number of active raises plus twice the sum of
  ended sizes plus $2\sum_d\max(0,i+d-k)$. Hence there is
  exactly one raise and it has size at least $a$. A larger
  raise would still give defect one at $a$, because its cost
  leaves too little room for any repeat to be capped there.
  The actual defect at $a$ is $2a$.
* For $h\ge2$, read zero and each distinct raise size.
  Write $b$ for the largest. The repeat total $T$ is strictly
  less than $k-b$. At $b$ the right side of the offset identity
  is $2T$. A rival with any repeat of size at least $k-b$
  would already contribute more. Therefore the repeat sum is
  constant over all these readings in both lists.

In the last case, between two consecutive sampled positions the
drop in $x_i+i^2$ gives the total weight $2a-1$ of the raises
ending in that interval. For a target size $a$ of multiplicity
$m_a$, the drop is $m_a(2a-1)$. A rival needs at least $m_a$
entries there since every size in that interval is at most $a$.
Position zero fixes the total number of raises. All the lower
bounds must therefore be equalities. Every one of the sizes in
that interval equals $a$.

This recovers the entire raise list and hence the total repeat
cost. [ReadingRaises.lean](lean/ReadingRaises.lean) handles all
three cases.

### Recover the repeats

For a cap $j$ read at position $k-j$. We use only caps at most
the repeat total. By then all raises have ended. We can read
$\sum_d\min(d,j)$ by subtracting the known square term and
dividing by two.

Use cap 1 to count the repeats. Sort the proposed repeat sizes.
For each adjacent pair $x\le y$, use cap $x+1$ if $x<y$, or cap
$x$ if $x=y$. This gives at most $v$ readings including the count.

To see why the rule works, remove matched entries from the
comparison, subtracting their contributions. Consider the
remaining smallest size $x$.

* If $x$ occurs once and a larger entry follows, the deficit
  $\sum_d\max(0,x+1-d)$ is one. This forces one copy of $x$
  and all other sizes at least $x+1$.
* If $x$ occurs several times and a larger entry follows, cap
  $x$ first rules out anything smaller. The deficit at $x+1$
  then counts exactly the copies of $x$.
* If all remaining entries equal $x$, their known total and
  count finish the proof. With two or more entries, cap $x$
  rules out smaller sizes, and the total leaves no room for a
  larger one. A single remaining size is determined by the total.

[ReadingRepeats.lean](lean/ReadingRepeats.lean) verifies the rule.
Together the two stages cost at most $h+v+1$. Repeated positions
need only be read once.

### Why a target with no repeats saves a reading

For each distinct raise size $b$ read $b-1$. If it occurs more
than once, also read $b$. These choices cost at most $h$ positions.
Start at the largest size and cancel a matching raise in both
lists at each step.

If the largest remaining size occurs once, the corrected reading
at $b-1$ is $2b-1$. A rival with no active raise contributes an
even number, and a larger active raise contributes too much.
A matching raise is forced. If $b$ occurs more than once, the
corrected reading at $b$ is zero. Since $b<k$, this excludes
repeats and larger raises. The preceding reading forces a raise
of size $b$. Cancel it and continue. The proof also works when
the rival initially has repeats.
See [ReadingPure.lean](lean/ReadingPure.lean).

## 2. Why every reading can be necessary

Assume separation. The following cost-preserving changes give
one rival for each region in the table. The changed offsets are
confined to that region. Write $j=k-i$ on the repeat side.

| Change in the rival | Possible positions of a difference |
|---|---|
| Split the smallest raise $x$ into $1,x-1$ | $0\le i<x$ |
| Replace adjacent raises $x,y$ by $x+1,y-1$ | $x\le i<y$ |
| Spend one unit of the largest repeat $d$ on the largest raise $b$ | $b\le i\le k-d$ |
| Replace adjacent repeats $x,y$ by $x+1,y-1$ | $x<j<y$ |
| Split the smallest repeat $x$ into $1,x-1$ | $0<j<x$ |

Skip the rows for an absent list. Use the middle row whenever
$v>0$. If there are no raises, put $b=0$ and create a raise of
one. Each adjacent-pair row is used once for every such pair.

For example, moving one unit between two repeats leaves their
capped sum unchanged when the cap is at most the smaller size
or at least the larger size. In the middle row, before $b$ the
extra raise contribution exactly balances the lost repeat cost.
After $k-d$ the old and new repeat both reach the cap.

All the indicated regions are disjoint, since $b+d\le k$ when
both lists are present. Every identifying set must meet each
region to eliminate its corresponding rival. There are $h$ on
the raise side, $v$ on the repeat side, and one more between
them exactly when $v>0$. This proves the matching lower bound.
See [ReadingSharp.lean](lean/ReadingSharp.lean) and
[ReadingFamily.lean](lean/ReadingFamily.lean).

Separation is sufficient, but other targets also need the full
number. At $k=r=3$, the target $H=[1],V=[2]$ has offsets
$(14,12,7,0)$. The rivals with lists $([], [3])$, $([2],[1])$
and $([1],[1,1])$ change just positions zero, one and two,
respectively. This requires three readings even though the
separation threshold for $h=v=1$ is four units of surplus.

## 3. Why ties can reduce the minimum so much

Suppose both lists have at least two entries and every size
equals $a\ge2$. Four positions suffice by section 1.

$$
0,\quad a,\quad k-a,\quad k-1.
$$

Could three suffice? Put $t=k-a$. Replacing two repeats of size
$a$ by $a-1,a+1$ changes only position $t$. Splitting one repeat
into $1,a-1$ changes only positions strictly after $t$. These
force two different readings.

Now split one raise into $1,a-1$. It forces a reading $p<a$.
If $p<a-1$, changing two raises to $a-1,a+1$ forces another
reading at $a-1$ or $a$. If $p=a-1$, replace two raises of size
$a$ by a single raise of one and increase one repeat from $a$
to $3a-1$. This alternative agrees at $a-1$ because the extra
repeat contribution exactly replaces both active raises there.
It agrees throughout $i\ge t$ because the repeat is capped.
A further reading before $t$ is unavoidable in either case.
This proves the exact minimum of four.
See [ReadingTies.lean](lean/ReadingTies.lean).

For $a=1$ the two counts already exhaust the budget. Positions
zero and $k-1$ determine the counts. In the second reading all
raises have ended since the first reading forces at least two
raises, each smaller than $k$. Merging two unit raises changes
only positions zero and one. Merging two unit repeats changes
only position $k-1$. These are disjoint since $k\ge4$, proving
the minimum of two. See [ReadingOnes.lean](lean/ReadingOnes.lean).

## 4. What was checked

The [Lean proof](lean/Readings.lean) is uniform in the height
and the list lengths. The [finite survey](reading_checks.py)
separately computes the minimum for every leading target at
budgets 1 through 189, covering all heights 1 through 18.

| Survey | Count |
|---|---:|
| Target partitions | 113,208 |
| Ordered target and rival pairs | 529,146,528 |
| Targets attaining the applicable bound | 3,950 |
| Separated targets, all attaining the bound | 3,088 |
| Targets with at least one repeat | 107,030 |
| Of these, targets requiring $h+v+1$ readings | 3,252 |

To minimise readings, store the set of rivals matching at each
position. Start with the constructive upper bound. Choose a
surviving rival and branch over positions that eliminate it.
Every successful solution must take at least one such position.
After a reading, keep only those rivals still matching. If one
branch leaves a subset of the rivals left by another, the first
is at least as good. The checker discards dominated branches
and stops exploring when no improvement is possible.

The illustration at 324 uses a second method. For each rival,
record where its offsets differ from the target. It is enough
to hit every inclusion-minimal set of differences. The checker
tests all sets of six positions for the separated target and
all sets of three positions for the tied target. Every such
choice fails. It then checks the displayed successful positions
against all 94,234 rivals and reports each intermediate count.

~~~sh
python3 reading_checks.py --example
python3 reading_checks.py --jobs 6
python3 reading_figure.py
cd lean
lake build
lake env leanchecker --fresh Readings
~~~

The [exact minimum for an individual target](MINIMUM.md) also
depends on height. The next argument shows how to find the smallest
set of positions from the two cost lists and the height, including
ties and consecutive sizes.
