# How many readings does this particular target need?

Take a staircase with 15 rows and spend 15 extra twos. Try spending
them as a raise of 1 and a repeat of 14. Now try two raises of 5 and
repeats of 2 and 3. Both targets take **three** readings to identify.
What happens if we add one row to the staircase, keeping those extra
costs exactly as they are?

![At surplus 15, adding one row takes the first target from three readings to two, and the second from three to four.](figures/reading-height.svg)

**The height matters.** Both lists can stay fixed, including every gap
and multiplicity, yet the minimum can go up or down. There is an
exact rule once we include the spare height $g=k-r$. It is a shortest
path calculation. It returns the positions as well as their number,
without generating the rival partitions or trying all reading sets.

~~~sh
python3 reading_minimum.py 15 --raises 5 5 --repeats 2 3
python3 reading_minimum.py 16 --raises 5 5 --repeats 2 3
~~~

The first command gives positions **4, 12, 14**. The second gives
**0, 4, 13, 15**. The alternative choice **0, 5, 13, 15** in the
diagram comes from a uniform four-reading proof.

[How the height changes the answer](#two-families) ·
[The exact rule](#the-exact-rule) ·
[Implementation](reading_minimum.py) · [Lean](lean/ReadingMinimum.lean)

## What is a reading?

The [staircase model](CORE.md) writes the budget as
$m=k(k+1)/2+r$, with $0\le r\le k$. A raise of size $a$ adds one
to each of the $a$ largest distinct sizes. A repeat of size $d$ adds
a copy of that size. Our target is two lists of positive costs $H,V$
with $\sum H+\sum V=r$. Order within either list is irrelevant.

A reading chooses one position $i$ and checks whether its offset
$x_i$ matches the target. We must rule out every other leading
partition at that budget. Rivals can spend the surplus in any way,
including changing the number of raises or repeats. The tested
positions can depend on the target. Write $\mu_k(H,V)$ for the
smallest number that works.

It is convenient to remove a known square term. The
[offset identity](lean/SquareOffsets.lean) gives

$$
y_i=x_i+i^2-k^2
=\sum_{a>i}(2a-1)m_a+2\sum_d \min(d,k-i)n_d,
$$

where $m_a,n_d$ are multiplicities in the target lists. Equality
of $y_i$ at a fixed position is exactly equality of $x_i$.
Positions start at zero. Position $k$ is a shared zero.

## Two families

### One more row can save a reading

For $d\ge2$, the target $H=[1], V=[d]$ satisfies

$$
\mu_k([1],[d]) =
\begin{cases}
3 & k=d+1,\\
2 & k\ge d+2.
\end{cases}
$$

At the tight height, replacing both costs by a repeat of $d+1$
changes only position zero. Shifting a unit from the repeat to
the raise changes only position one. Splitting the repeat into
$1,d-1$ changes only later positions. Three are necessary and
the [general upper bound](READINGS.md) supplies them.

With a spare row, read position 1 and cap $d-1$ (position
$k-d+1$). At 1 every rival repeat fits. The defect
$2r-y_1=2$ forces a unit raise or two raises still active.
At the other reading $y=2(d-1)$. The second position is at
least 3. If two raises were active at 1, either both are still
active, exactly one is, or neither is. Both active would leave
the defect at 2. One active gives an odd reading. Neither
active leaves too little repeat cost. A unit raise is therefore
forced. The remaining total $d$ loses one unit at cap $d-1$,
so the repeat is $d$. The middle and split rivals still force
two different readings. [Lean proof](lean/ReadingHeight.lean).

### One more row can cost a reading

Take $a,b\ge2$, $H=[a,a]$, $V=[b,b+1]$ and $k=2a+2b+1+g$,
where $g\ge0$. Then

$$
\boxed{\quad \mu_k([a,a],[b,b+1]) =
\begin{cases}
3 & a>b+2+g,\\
4 & a\le b+2+g.
\end{cases} \quad}
$$

To see the transition, suppose we have just three readings.

* Splitting a raise requires a position before $a$. Moving one
  unit between the tied raises requires $a-1$ or $a$.
* Splitting the smaller repeat requires a cap in $[1,b-1]$.
  Moving one unit from the smaller to the larger requires a cap
  in $[b,b+1]$.

The two repeat readings lie strictly after $a$. So the only
early reading must be $a-1$. Consider the rival

$$
H'=[1],\qquad V'=[b,2a+b].
$$

It agrees at all caps up to $b+1$. It also agrees at $a-1$
exactly when the long repeat fits there, that is,
$2a+b\le k-a+1$, or $a\le b+2+g$. In that range a fourth reading
is necessary. Positions $0,a,k-b-1,k-1$ work. The first two
recover the raises and total repeat cost, and the last two
hit the required repeat intervals.

When the long repeat does not fit, read $a-1,k-b-1,k-1$.
At the middle reading there cannot be two active raises by cost,
and there cannot be one by parity. So the repeat total is at
least $2b+1$. The last reading now forces exactly two repeats.
At $a-1$ the defect $2r-y_{a-1}$ is two. It counts active raises,
twice the total ended raise cost and twice the repeat cost lost
to clipping. There are only three cases.

1. Two active raises use at least $2a$. This forces both to be
   $a$ and the repeat total to be $2b+1$. The two repeats fit
   under cap $b+1$, so they must be $b,b+1$.
2. One unit raise has ended, and no repeat cost is lost. At cap
   $b+1$ the smaller repeat must be $b$. The other is $2a+b$,
   which does not fit at $a-1$.
3. There are no raises and one unit is lost to clipping.
   The same argument gives repeats $b,2a+b+1$. More than one
   unit is lost at $a-1$.

This proves the formula. With $b=2$ the rise occurs at $g=a-4$
for every $a\ge5$. It can be delayed for arbitrarily many rows.
See [the lower bounds](lean/ReadingJump.lean),
[the three positions](lean/ReadingJumpUpper.lean) and
[the combined theorem](lean/ReadingMinimum.lean).

## The exact rule

Start from the sorted distinct sizes and multiplicities. Differences
from the previous size, starting at zero, give the same data. The
only other input is $k$, or equivalently $g$. The [earlier bound](READINGS.md)
tells us how many readings always suffice. Here we minimise over
**all** sets of positions.

### Split at a rival's repeat total

Let $T=\sum V$. For a possible rival repeat total $U$ between zero
and $r$, put $p=k-U$. A rival has raises of total $r-U\le p$.
Each of its repeats costs at most $U$. These two inequalities
separate the constraints on its lists $h,v$.

| Position | What a matching rival must satisfy |
|---|---|
| $i\le p$ | $y_i=2U+\sum_{a\in h,\ a>i}(2a-1)$ |
| $i>p$ | $y_i=2\sum_{d\in v}\min(d,k-i)$ |

For fixed $U$, **any** matching left list can be combined with
**any** matching right list. At $U=T$ both lists must be unique.
For every other $U$ one side must be impossible. This is necessary
and sufficient by the table. [Lean proves the split and the path
criterion](lean/ReadingCuts.lean).

Sort the readings and include a start marker $-1$ and end marker
$k$, both free. Assign $U$ to the one gap $(i,j)$ between
consecutive readings with $i\le p<j$. Assign $U=0$ to the last
gap. Thus the test for that $U$ needs only the prefix ending at
$i$ and the suffix starting at $j$.

### Which positions cannot be skipped?

At $U=T$ we can solve the entire repeat side from the support and
multiplicities. Add a sentinel zero to the support. Use caps $c=k-i$.

1. Take the open interval between consecutive support sizes whenever
   it contains an integer.
2. Take the single cap $d$ for any repeated size $d$, or any positive
   supported size with both neighbours present. Count it once.
3. For a maximal consecutive run of exactly two positive sizes,
   each appearing once, take that pair. Exclude the run containing zero.

![For repeats 3, 4, 8, 8, 9, 10 one reading from each of five disjoint intervals suffices when the repeat total is known.](figures/repeat-windows.svg)

These intervals are disjoint. Hitting each one is **equivalent** to
recovering the repeats when their total is fixed. Their number is the
exact cost of that separate task. The [short proof](REPEAT-WINDOWS.md)
and [Lean theorem](lean/ReadingWindows.lean) cover arbitrary lists.

In addition, when $V$ is nonempty, every full solution must read
in $[\max(H\cup\{0\}), k-\max V]$. Move one unit from the largest
repeat to the largest raise. Remove a zero repeat and create a
unit raise if necessary. Before this interval the changes cancel.
After it the repeat is capped and the raise has ended.
[Lean proves this for all ties and unit costs](lean/ReadingHeight.lean).
This interval can overlap a repeat window. A single reading there can
do two jobs.

### Left of the cut

Suppose the first reading on the left is $e$ and the last is $i$.
The raises ending by $e$ have some total $B$. For every pair of
successive readings $a<b$ on the left, the block of raises in $(a,b]$
has known odd-weight sum $w=y_a-y_b$. Complete the list of blocks
with $(i,k]$ of weight $y_i-2U$. Using $k$ as upper bound is harmless
because the total cost will already force each entry to be at most
$r-U$. Negative weights are impossible.

For a block with $n$ entries the sum of their sizes is $s=(w+n)/2$.
Exactly the following counts occur.

$$
n\equiv w\pmod 2,\qquad
\left\lceil\frac{w}{2b-1}\right\rceil \le n \le
\left\lfloor\frac{w}{2a+1}\right\rfloor .
$$

Indeed $n(a+1)\le s\le nb$ is equivalent to these bounds.
Start all entries at $a+1$ and distribute the remaining units
up to $b$. At fixed feasible $n$ the multiset is unique exactly when

$$
\min\{n,\ b-a-1,\ s-n(a+1),\ nb-s\}\le1.
$$

One entry, at most two available sizes, or at most one unit from
either extreme all force the answer. Otherwise choose two entries
strictly inside the bounds. This is possible because there are
at least two units of room at each extreme. Move one unit from
the smaller to the larger to produce a different multiset.
See [the bounded sum proof](lean/ReadingRectangle.lean).

The constraint joining all blocks is particularly simple.

$$
D=2r-y_e=2B+\sum_{\text{blocks}}n.
$$

It follows by adding the odd weights back to the counts. Conversely
this equation and the weights force the correct total raise cost
and every reading. For $e=0$ we have $B=0$. Otherwise every
nonnegative $B$ is possible using ones, and its partition is
unique exactly when $e=1$ or $B\le1$.

Store a range $[L,M]$ in steps of two for the unspent part of $D$.
At $e=0$ start with $[D,D]$, otherwise $[D\bmod 2,D]$. If the
next block permits counts $[l,u]$ in steps of two, replace the
range by $[L-u,M-l]$, discarding negative values while preserving
parity. An empty range stays empty. This works because ordinary
integer intervals add without gaps after dividing out the step.
At the cut the final block must intersect this range. Its parity
already agrees, since both parities equal that of $y_i$.

For uniqueness at $U=T$, the target itself supplies a feasible count
for each block. Check its within-block uniqueness as above. The counts
can change exactly when **one component can increase by two and a
different component can decrease by two**. Necessity follows from
the fixed sum, and making that exchange proves sufficiency. Include
$2B$ as a component. Record two flags for whether some earlier
component can rise or fall, and reject a conflicting new component
before updating the flags. These uniqueness checks apply only while
reading through the target cut. [Lean checks the count arithmetic
and exchange test](lean/ReadingCounts.lean).

With no left readings every total is feasible, and the target
raise list is unique exactly when its cost is at most one.

### Right of the cut

Work from position $k$ towards the left, so the caps increase.
For cap $c$ we need the value $S(c)=y_{k-c}/2$. Odd corrected
readings are impossible on this side. The successive differences
of $S$ are the counts of repeats of size at least $1,2,\ldots$.
They are nonincreasing nonnegative integers. Conversely each such
sequence gives a repeat list by taking the drops in these counts.

Start at $(0,0)$ and append the observed points $(c,S(c))$.
For each segment of length $n$ and increase $w$, the slopes
must sum to $w$. If the incoming upper bound is $R$, we need
$0\le w\le nR$. The largest possible last slope is $\lfloor w/n\rfloor$.
Attain it by putting the larger entries first and using slopes
differing by at most one. This choice leaves the most room for
all future segments, so it suffices to pass just this one integer
to the next step. Initialise $R=r$ and keep a separate impossible
state for failed tests.

Finally append $(U,U)$, because all repeats fit by cap $U$.
For last observed cap $c<U$ this requires

$$
0\le U-S(c)\le (U-c)R.
$$

With no right readings every total is feasible, including zero.
[Lean proves the criterion](lean/ReadingSlopes.lean).

### The minimum as a shortest path

A vertex at a chosen position $i$ stores a left summary $P_i$
through $i$ and a right summary $R_i$ from $i$ onwards.
Compute the possible right summaries backwards from $k$.
Then travel forward from the empty prefix at $-1$.
For each possible next reading $j>i$ and right summary $R_j$,
allow the edge precisely under the following conditions.

* No required interval lies strictly between $i$ and $j$.
* Adding $j$ to $P_i$ gives $P_j$ without a target ambiguity,
  and prepending $i$ to $R_j$ gives $R_i$. Omit the update for a
  free marker on its own side.
* For every $U$ assigned to the gap, $P_i$ and $R_j$ pass the cut
  test above. The repeat intervals have already enforced repeat
  uniqueness at $T$.

For each allowed edge update the best distance by taking the smaller
of the old value and

$$
d(i,P_i,R_i)+\mathbf{1}_{j<k}.
$$

Initialise the start at zero and other distances at infinity. The
distance to the end is $\mu_k(H,V)$. The [implementation](reading_minimum.py)
keeps the lexicographically first shortest list. It stores possible
totals as bits, so a single intersection tests a whole gap.

**Why this minimises exactly.** Any identifying set gives a path by
computing its summaries in the two directions. Conversely the endpoint
conditions and the two update equations force every summary on a path
to be the actual summary of its readings. Each total is tested exactly
once. The split then excludes every rival. If two partial paths reach
the same vertex, any continuation of one works for the other, so only
the shorter prefix need be kept. The impossible state on one side
rules out that side for the totals that use it. It does not invalidate
cuts elsewhere.

All positions $r\le i\le k-r$ have the same corrected value for
each possible rival. Retain only the first such position. For
$r>0$ this leaves at most $2r$ real positions. Each left range
has endpoints between 0 and $2r$ and two flags, and each right
bound is at most $r$. Including the impossible states, the graph
therefore has $O(r^4)$ vertices and at most $O(r^6)$ transitions
before pruning. Each transition costs polynomial time. This is
polynomial in the numerical surplus, which may be large compared
with the number of distinct costs. The empty target needs zero
readings.

### How long can height matter?

**Update.** The [one-step theorem](HEIGHTS.md) proves that the
minimum can change only once and gives the sharp last possible
height of a change at each surplus. The earlier bound below is
a shorter way to see why the search over heights is finite.

For $r\ge1$ the answer is constant for all $k\ge2r-1$.
At $k\ge2r$ the variable portions at the two ends are disjoint
and the middle tells us only the repeat total. At $k=2r-1$,
position $r-1$ can replace a middle reading. No repeat is clipped
there, and the only possible active raise has size $r$ and uses
the entire surplus. Its contribution is odd. Agreement still
forces equal repeat totals. Thus a certificate can be transported
in either direction without increasing its length.
[Lean proves this stabilisation](lean/ReadingStable.lean).
For $r=2$ the target $[1],[1]$ needs two readings at height two
and one at height three, so $2r-2$ does not work for all $r$.

## Verification

* [Lean](lean/README.md#exact-minima-and-height) checks the
  characterisation by cuts, the repeat interval theorem, the
  individual count and slope tests, stabilisation and the two
  families. The proof above joins these ingredients into the
  compressed search. The Python implementation and its state
  compression have no end-to-end Lean verification.
* The [independent checker](minimum_checks.py) builds raw offsets
  and minimises by eliminating rivals. Through height 18 it agrees
  on **113,208** minima, including all **3,950** targets attaining
  the earlier bound. Through height 8 it also agrees for every one
  of **155,030** choices of target and subset, including nonminimal
  and unsuccessful sets.
* A separate run varies height from $r$ to $2r$ for every positive
  surplus through 15. This covers **163,886** target and height
  combinations. Stabilisation covers every larger height. The
  first increase occurs at surplus 15. Among its 3,956 targets
  only the two in the opening diagram have a minimum that changes
  with height. These are finite survey results.

~~~sh
python3 minimum_checks.py
python3 minimum_checks.py --surplus 15
python3 repeat_windows.py --through 24
python3 minimum_figure.py
cd lean
lake build
lake env leanchecker --fresh ReadingMinimum
~~~
