# Can the minimum ever change twice?

Give a staircase 23 extra twos. Spend them on raises of 2, 8 and 8,
and repeats of 2 and 3. At height 23, four well-chosen readings
identify this target. At 24, four still suffice. At 25 we need five.

What happens at 26, or 260, or a million? Could the number go down
again as the two ends of the staircase move further apart?

**It stays at five forever. For every target, the minimum changes
at most once, and only by one reading.** There is even a formula
for the only height where an increase can happen.

![Four targets with surplus 23. The first drops from three to two at height 24. The next rises from three to four at height 28. The third rises from four to five at height 25. The fourth stays at four.](figures/reading-profile.svg)

[The theorem in Lean](lean/ReadingProfile.lean) ·
[The no-oscillation proof](lean/ReadingMotion.lean) ·
[Calculate the whole profile](reading_profile.py) ·
[The latest possible change](#the-last-possible-change)

## What stays fixed?

Start with the staircase $k,k-1,\ldots,1$. A raise of size $a$
increases its largest $a$ distinct sizes by one. A repeat of size
$d$ adds another copy of that size. Fix the two lists of positive
costs $H,V$ and their total $r=\sum H+\sum V$. Every height $k\ge r$
is allowed. The budget $k(k+1)/2+r$ grows with the staircase.

A reading checks one offset at a position we select for the target.
The [minimum](MINIMUM.md) $\mu_k(H,V)$ is the fewest readings that
rule out every other leading partition of that budget. A rival can
change both lists and their lengths. We ignore order within each list.

## The rule for an individual target

1. **A decrease.** Exactly the targets $H=[1]$, $V=[d]$ drop at
   $k=r+1$. For $d=1$ the minimum goes from two to one. For $d\ge2$
   it goes from three to two.
2. **A possible increase.** Both lists must be nonempty. Write
   $b=\max H$ and $d=\max V$. The largest raise must occur exactly
   twice. The two largest repeats must be $d-1,d$, each occurring
   once, with $d\ge3$ and no repeat of size $d-2$. The only possible
   height of the first higher value is

   $$
   \boxed{K=3b+d-2.}
   $$

   If $K\le r$ the minimum is constant throughout the allowed range.
   Otherwise compute it at $r$ and $K$. The first answer holds for
   $r\le k<K$ and the second for all $k\ge K$. They may be equal.
3. **All other targets** have a constant minimum. This includes all
   targets with one or both lists empty.

[Lean proves the alternatives](lean/ReadingProfile.lean) and
[the exceptional family](lean/ReadingMotion.lean). The rule describes
the number of readings. Their positions can move with height.

~~~sh
python3 reading_profile.py --raises 2 8 8 --repeats 2 3
python3 reading_profile.py --raises 1 1 8 8 --repeats 2 3
python3 reading_minimum.py 25 --raises 2 8 8 --repeats 2 3
~~~

### Why the two bottom rows diverge

Both have $b=8$, $d=3$ and $K=25$. At heights 23 and 24 both
can use positions $0,7,k-3,k-1$. At height 25 consider the rival

$$
H'=[1,1,1],\qquad V'=[2,18].
$$

It spends the same 23 units. The largest repeat reaches exactly
to the cap $25-7=18$ at the early reading. For the third row of
the diagram, the raw offsets at the four positions now agree.
At height 24 the cap was only 17, so the rival fell short.

In the fourth row the target has four raises. Position zero counts
them. Shifting 15 units from raises to repeats leaves just three
units for raises, too few for four positive costs. The four readings
keep working. The [calculator](reading_minimum.py) also checks
minimality over all choices of positions. A single surviving rival
alone would only show that one particular choice fails.

## Why there can be at most one step

Put $A=\sum H$ and $T=\sum V$. The [offset identity](lean/SquareOffsets.lean)
removes a known square term from a reading at position $i$.

$$
y_i=x_i+i^2-k^2=W_H(i)+2S_V(k-i),
\qquad W_H(i)=\sum_{a\in H,\ a>i}(2a-1),
\qquad S_V(c)=\sum_{d\in V}\min(c,d).
$$

The same formula holds for every rival. Its corrected reading is
equal to the target's precisely when its raw offset is equal.

### Separate the two ends

Imagine first knowing both totals. Let $L$ be the minimum number
of positions below $A$ that identify the raises among lists of
total $A$. Let $R$ be the number of [repeat intervals](REPEAT-WINDOWS.md).
One cap in each interval is necessary and sufficient to identify the
repeats at total $T$.

In any successful set, the readings before $A$ must already solve
the first problem. All raises of total $A$ have ended by position
$A$. Every repeat interval lies at a cap below $T$, so its reading
is later than $k-T\ge A$. Thus the two requirements cost at least
$L+R$ distinct readings. See [ReadingSplit](lean/ReadingSplit.lean).

Outside the exceptional family, **one more reading always suffices**.

$$
L+R\le\mu_k(H,V)\le L+R+1.
$$

Here is the central case of the upper bound. With at least two
raises, add a reading at $b=\max H<A$ and take the right endpoint
of each repeat interval as a cap. At $b$ the corrected value is
$2T$. A larger rival repeat total cannot match. A repeat clipped
there would alone contribute twice $k-b$, already more than $2T$.

A smaller rival repeat total would need active raises at $b$.
The selected repeat caps include one that gives either $2T-2$,
or $2T$ at a position too late for two active raises. In moving to
that cap, losing any active raise would cost at least three units.
If all stay active, no repeat can be clipped, by the budget, and
the value cannot fall at all. In the equal-value case the one
possible active raise has odd weight, also impossible. For $T\le1$
there is no room for the necessary positive even raise weight.

The same proof works if an early reading already lies between $b$
and $A-1$, in which case it saves the extra reading. With no raises
use position zero. With one nonunit raise use the [two neighbouring
positions](READINGS.md#recover-the-raises), which cost at most $L+1$.
[ReadingPlateau](lean/ReadingPlateau.lean) also handles the single
unit raise, including the boundary where its first position after
the raise coincides with the repeat total.

### When all available readings have a job

A change can now only be between $L+R$ and $L+R+1$.
Consider a successful set of size $L+R$. If an early test already
sees all raises ended, the preceding argument works at every height.
Otherwise all early positions $P$ are below $b$, and every late
cap in $Q$ must belong to a repeat interval.

Whenever there are repeats, a reading must lie in $[b,k-d]$.
Moving one unit from the largest repeat to the largest raise
would be invisible outside that interval. Use $b=0$ for no raises.
As the early tests miss this interval and every repeat cap is at
most $d$, the set $Q$ must include $d$. A repeat interval containing
$d$ comes from a tie there or an isolated pair $d-1,d$.
In either case $2d\le T+1$.

The reading at $k-d$ is now too late for two active raises. One
would give an odd corrected reading. So every matching rival has
repeat total at least $T$. Equality is settled by the two fixed-total
tests. Only a rival with **more** repeat cost can remain.

### Why a rival can survive the move to a taller staircase

Suppose a matching rival $h,v$ has shifted some cost from raises
to repeats. At an early reading $i$ let $f_i$ be the total repeat
cost lost to clipping. It starts at zero, never decreases, and
can be positive only after all the rival raises have ended. The
early equations become

$$
2A+W_h(i)=W_H(i)+2\sum h+2f_i.
$$

The key [replacement lemma](lean/ReadingTransport.lean) gives
another raise list $t$ with $\sum h\le\sum t<A$ satisfying the
same equations with **every loss set to zero**. The amount $s$
shifted to repeats is now $A-\sum t$.

To see why this works, take the last early reading $p$. If it
has no clipping, keep the rival raises. Otherwise the rival has
no active raises there, so the target's active weight is positive
and even. Remove two active raises from the target. They contribute
the same total weight at every early reading. Putting one unit of
cost back into the remaining raises without changing their weights
at the readings gives precisely the required equations.

If zero is unread, insert a unit raise. If zero is read, it fixes
the original raise count. The rival now has two more raises than
the shortened target at zero and no more active raises at $p$.
Some consecutive readings must therefore bound a block in which
the rival ends more raises. Its block weight is at most the target
block weight and has the same parity, because the loss never
decreases. The [count interval](MINIMUM.md#left-of-the-cut) then
allows two extra entries at the original block weight. Their
addition costs exactly one unit. At the last reading the new
active weight is nonnegative, so the transfer is no bigger than
the amount the rival was already showing there above $T$.

Cap the rival repeats at $k-p$. Their sum is at least $T+s$.
Capping them further at $d$ gives exactly $T$, by the reading
at $k-d$. Trim them between these two bounds to total $T+s$.
Every late cap is preserved and the new repeats fit at every
early position. They will continue to fit at any greater height.
This proves that failure of these tests persists upwards.
[ReadingExtension](lean/ReadingExtension.lean) handles the full
construction, including the empty prefix.

Consequently a successful set of $L+R$ readings at a taller
height gives one at every smaller admissible height. With the
one-reading upper bound this leaves only a single possible rise.
For $V=[]$ one can always spend the transfer on unit repeats,
so this case is constant. The [exceptional decrease](MINIMUM.md#one-more-row-can-save-a-reading)
is the only other possibility.

### Why the threshold is exactly $3b+d-2$ when a rise occurs

Apply the replacement lemma to any surviving rival. The next
[Lean lemma](lean/ReadingTransport.lean) reduces its transfer
to one of two possibilities.

* If the last early position is below $b-1$, shrink a largest
  raise by one. If the replacement list has an active raise at
  $b-1$, increase that raise until only one unit of saving remains.
  Either way a transfer of one works. With no early tests the same
  conclusion is immediate whenever there is raise cost to transfer.
* Otherwise position $b-1$ is read and the replacement has no
  active raise there. The number of target raises of size $b$
  must be even. If more than two remain active, the block argument
  above can remove just two and return one unit, leaving an active
  raise that can absorb the excess. The only remaining case has
  exactly **two** raises of size $b$ and the equation at $b-1$
  forces $s=2b-1$.

A transfer of one fits at every height by extending a largest
repeat. Two copies of the largest repeat can share $2b-1$ at
every height as well, since $k\ge2b+T$. So height can matter
only for a unique largest repeat. Its window then requires the
isolated pair $d-1,d$.

Truncating the rival repeats at $d$ leaves total $T$ and preserves
all repeat-window readings. Uniqueness at this total forces the
truncated list to equal $V$. Only one copy can therefore absorb
the extra cost. The whole transfer fits precisely when

$$
d+(2b-1)\le k-(b-1)
\quad\Longleftrightarrow\quad k\ge3b+d-2.
$$

This is the sole place where a rival can become newly possible.
[ReadingLocation](lean/ReadingLocation.lean) proves this even when
the original rival had clipping. [ReadingProfile](lean/ReadingProfile.lean)
gives the two-evaluation rule for the minimum itself.

## The last possible change

For each fixed surplus $r$ there is an **earliest** height $D(r)$
from which every target of that surplus is stable. It is $r$ for
$r=0,1$. For $r\ge2$ the answer is

$$
\boxed{D(r)=r+
\begin{cases}
\max(1,(r-13)/2) & r\text{ odd},\\
\max(1,(r-16)/2) & r\text{ even}.
\end{cases}}
$$

For example $D(23)=28$ and $D(24)=28$. At surplus 23 the earlier
$2r-1$ bound guaranteed stability only from height 45.

To derive the two constants, write $B=\sum H-2b$ for the other
raise cost. A rise requires $T\ge2d-1$ and $d\ge3$. Its spare
height satisfies

$$
2(K-r)=r-(3B+3T-2d+4).
$$

The subtracted quantity is at least 13, achieved for $B=0$,
$T=5$, $d=3$. When $r$ is even, $B+T$ must be even too.
For $d=3$ this forces $B+T\ge6$, giving at least 16.
For $d\ge4$ we already have $3T-2d+4\ge4d+1\ge17$.
The exceptional decrease accounts for the minimum one spare row.

The bounds are attained. The lists $[a,a],[2,3]$ for odd $r=2a+5$
rise at $a-4$ spare rows for $a\ge5$. For even $r=2a+6$, use
$[1,a,a],[2,3]$. These rise at $a-5$ spare rows for $a\ge6$.
In the smaller range take $[1],[r-1]$ to force the change at
the first spare row. Lean proves the [odd family](lean/ReadingMinimum.lean),
[even family](lean/ReadingEven.lean) and
[exact universal threshold](lean/ReadingDeadline.lean).

## Verification

The structural claims above are general Lean theorems. In particular
the proof of no oscillation does not depend on a search bound.
The [calculator](reading_profile.py) uses the separately tested
[minimum search](reading_minimum.py). Its Python implementation
has no end-to-end Lean proof.

The [checker](profile_checks.py) compares the profile with raw offset
enumeration at heights $r$ through $2r$ for every positive surplus
through 15. All 163,886 target and height combinations agree. A second
check generates every target through surplus 42 passing the top-cost
conditions with $K>r$. Of 1,374 eligible targets, 1,085 rise and 289
stay constant. This second check uses the minimum search at additional
heights. The three counts describe that finite survey.

~~~sh
python3 profile_checks.py
python3 profile_figure.py
cd lean
lake build
lake env leanchecker --fresh ReadingProfile
~~~
