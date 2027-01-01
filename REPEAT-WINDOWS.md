# Exact repeat readings when the repeat total is known

Let $V$ be a multiset of positive repeat sizes with known total $T$.
For $1\le j<T$ read

$$
S(j)=\sum_{d\in V}\min(j,d).
$$

At staircase height $k$, this is the information in the offset at
$i=k-j$ whenever the repeat total is fixed. Indeed $k-j$
exceeds the raise total and the offset is $k^2-i^2+2S(j)$. At
$i\le k-T$ all repeats contribute their full cost, giving no
further information about their distribution. See the [full reading
problem](MINIMUM.md) for how to handle an unknown total.

## Disjoint intervals give the exact answer

Let $m_d$ be the multiplicity of $d$ and add a single sentinel 0 to
the support, $A=\{0\}\cup\{d:m_d>0\}$. Make three lists of intervals
of integer caps.

1. For each consecutive pair $x<y$ in $A$ with $y-x\ge2$, take
   $[x+1,y-1]$.
2. For each positive $d$ with $m_d\ge2$ or with both $d-1,d+1\in A$
   and $d\in A$, take the singleton $[d,d]$. Count it once.
3. For a maximal run of exactly two consecutive positive sizes $d,d+1$
   in $A$ with $m_d=m_{d+1}=1$, take $[d,d+1]$. In particular
   $d-1\notin A$ and $d+2\notin A$. The run containing 0 cannot qualify.

**A set of caps identifies $V$ among all partitions of $T$ if and only
if it hits each listed interval.** The intervals are pairwise disjoint.
The exact minimum is their number, and the number of minimum sets is
the product of their lengths. Choose one arbitrary cap per interval.
The empty list and $[1]$ need no readings.

![Six repeats of total 42 determine five disjoint windows, with twelve optimal choices.](figures/repeat-windows.svg)

For example $V=[3,4,8,8,9,10]$ gives $[1,2]$, $[3,4]$, $[5,7]$,
$[8,8]$ and $[9,9]$. Five readings suffice and there are twelve minimum
sets. A hundred copies of 8 alone give $[1,7]$ and $[8,8]$, so they
need exactly two readings. These intervals take one pass after sorting
the distinct sizes, with no array of length $T$.

## Why the intervals are necessary

Two moves keep the sum fixed and each has an exact set of affected caps.

* For $x<y$ in $A$ with $y-x\ge2$, replace $x,y$ by $x+1,y-1$,
  treating $x=0$ as an extra zero. The reading increases by one
  precisely at $x<j<y$.
* For any two actual occurrences $x\le y$, replace them by $x-1,y+1$,
  dropping a resulting zero. The reading decreases by one precisely
  at $x\le j\le y$.

These differences follow by inserting the two terms in $S(j)$.
A gap in the support forces the first kind of interval by the first move.
A repeated size forces its singleton by the second move. An interior
point $d$ of a consecutive run forces its singleton by the first move
on $d-1,d+1$. A two-point run of singletons forces the last kind of
interval by the second move.

Conversely, hitting all the listed intervals meets every interval of
both moves. An open interval either contains a gap between consecutive
support values or contains an interior point of a run. A closed interval
for two actual occurrences either contains such an open interval, is a
repeated singleton, or has adjacent endpoints. In the adjacent case it
contains a forced singleton unless it is itself a two-point run of
singletons. This includes runs starting at the sentinel.

## Why no other rivals escape

Let $F$ be the target capped sum and $G$ a rival's capped sum.
Both functions start at zero and end at $T$ at cap $T$.
Their slopes, the differences between consecutive values, are
nonincreasing integers. The slope from $j$ to $j+1$ counts
entries larger than $j$. Hence the drop in slope at a positive
integer $j$ counts the copies of $j$.

First suppose $G<F$ somewhere. Pick a maximal run of such integer
caps $a<j<b$. On the first step into the run the target slope
exceeds the rival slope by at least one. On the last step out
it is smaller by at least one. Since rival slopes never increase,
the target slope has fallen by at least two. So at least two
target occurrences $x,y$ lie strictly inside the run. The closed
interval between them has no agreeing reading. This contradicts
the interval test above. Hence $G\ge F$ everywhere.

Now suppose $G>F$ on a maximal run $a<j<b$. At $a$ and $b$ the
two functions agree. The target slope must drop at $a$ if $a>0$.
Indeed, just before $a$ the rival slope is at most the target
slope and just after $a$ it is larger. The rival slope cannot
increase. The same reasoning at $b$ forces a target drop there,
using also the constant continuation of both functions after $T$.
Thus $a,b$ are support points, allowing the sentinel at zero.
Their open interval has no agreeing reading, again a contradiction.

All capped sums are therefore equal and their slope drops recover
every multiplicity. [Lean proves both directions and the exact
minimum](lean/ReadingWindows.lean).

## When does the repeat term really cost one reading per repeat?

The minimum equals $|V|$ exactly when **there is no unit repeat and
every run of consecutive sizes contains at most two occurrences,
counting multiplicity**.

A nonempty run starting at 1 joins the sentinel. If it contains $r$
distinct positive sizes it costs $r-1$ singletons, plus one if its last
size repeats. This saves at least one reading. Every other run pays for
one preceding gap. A run of one size then costs one if single and two
otherwise. A run of two sizes costs two unless both sizes repeat, in
which case it costs three. For $r\ge3$ sizes the cost is $r-1$ plus
one for each endpoint whose multiplicity exceeds one. This is less
than the number of occurrences. Summing gives the criterion.

The [checker](repeat_windows.py) tests the stronger interval claim
by comparing every rival with every target. For each target every
listed interval must itself be the exact disagreement set of some
rival, and every rival's disagreement set must contain a listed
interval. This checks all possible sample sets at once. Through total
24 it covers 7,338 targets and 6,674,654 ordered rival comparisons.

~~~sh
python3 repeat_windows.py --through 24 --jobs 6
~~~
