# What stays the same when two pairs become a triple and a single?

Start with thirteen pairs and seven twos in the all-low sum. Raise
pairs 4, 5, 7 and 8. Now make eight individual visits.

| Visits | High choices | Runs of consecutive ones | Free twos |
| ---: | --- | --- | ---: |
| 0 | `0001101100000` | 2 and 2 | 3 |
| 8 | `0000011100100` | 3 and 1 | 3 |

![In eight visits two runs of two become a triple and a single. The seven boxes form three rows of lengths 3, 3 and 1.](figures/partition.svg)

Both words have the smallest number of high choices on this cycle.
Counting the lengths of the runs gives different answers. Yet each
word encodes the **same partition of seven**, namely $3+3+1$.

This gives us a way to organise cycles for any budget $b\ge1$ when
there are at least $2b-1$ [disjoint pairs](THEORY.md#disjoint-pairs).
A partition of $b$ is a list of positive integers adding to $b$, in
decreasing order with ties allowed.

**Theorem.** Each visit cycle has a partition of $b$ that we can read
at any minimum of the number of high choices. Its largest part is the
maximum number of free twos. Every partition of $b$ occurs for every
$n\ge2b-1$. The partition is also constant on each full-turn cycle. A
[direct calculation](#a-direct-calculation-at-any-word) recovers it
from any word, even between minima.

| Twos | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Distinct partitions | 1 | 2 | 3 | 5 | 7 | 11 | 15 | 22 | 30 | 42 |

Different cycles can have the same partition, even with different
periods. For instance, at eight pairs and three twos the isolated
ring has periods three and nine, both with partition $1+1+1$.
Finding the period still requires information about spacing.

## How to read the partition

Read a 1 as a high choice, a 0 as a low choice. Keep the next pair
to visit at the front. One visit $V$ removes the front bit and puts
its updated value at the back. A 1 releases a two. A 0 spends a two
if available. A full turn is $V^n$.

Choose a word of minimum weight $r$ on the **whole visit cycle**.
Looking only at the ends of turns can miss the minimum. Set $a=b-r$,
the free supply at that word.

Now scan the bits with an empty counter that can hold up to $k$ units.
At a 1 pick up a unit if there is room. At a 0 put one down if possible.
Call the number of successful pickups $C_k$. The scan leaves the word
unchanged. Set

$$
E_k=\min(k,a)+C_k,\qquad E_0=0.
$$

Draw a column of height $E_k-E_{k-1}$ for each $k$ starting at one.
Read off the **row lengths**. These are the parts of the partition.

For either word at the top, a counter of capacity one makes two
pickups. At capacity two the first word fills the counter on its first
pair, frees just one place in the gap, and picks up only one unit from
the next pair. The second word takes two units from its triple and one
from its single. Both take all four units at capacity three.

| Capacity $k$ | Word pickups $C_k$ | Free contribution | Total $E_k$ | Column height |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 3 | 3 |
| 2 | 3 | 2 | 5 | 2 |
| 3 | 4 | 3 | 7 | 2 |
| 4 and up | 4 | 3 | 7 | 0 |

Columns of heights 3, 2 and 2 give rows of lengths 3, 3 and 1.

## Why this gives a conserved quantity

### A closed scan

Imagine placing the free supply in a reservoir just before the word.
Let a counter of capacity $k$ travel once around this circle. Call it
a probe. At a bit it follows the scan rule above. At the reservoir,
if it arrives carrying $c$ and sees $f$ free twos, it puts down all
$c$ and picks up

$$
t=\min(k-c,f).
$$

The available room is measured **before** putting anything down. This
is a calculation on the given state. The probe does not change the
underlying bits or the supply.

A scan is closed if the load at the end equals the one at the start.

### A direct calculation at any word

We can read the partition **without finding a minimum or running the
orbit**. Use this calculation at each capacity $k$.

1. Scan the bits once from empty. Call the final load $c$.
2. Start with $c$ at the reservoir, pick up $\min(k-c,f)$ and scan
   the bits again. Count only the pickups on this second circuit,
   including the reservoir. Use that total as $E_k$.

To prove the second circuit closes, let $w$ be the current number
of ones. If $f=0$ the reservoir always sends the probe into the
word empty. If $f>0$, the number of zeros minus the number of ones is

$$
n-2w=n-2b+2f\ge2f-1\ge f.
$$

Any probe leaving the reservoir carries at most $f$, so it must
reach zero load somewhere in the word, possibly at the start.
Otherwise every zero would cause a drop, enough to empty even the
largest possible initial load. A probe started empty never carries
more, since the bit updates are nondecreasing in the incoming load.
The two probes thus meet at zero and agree from then on.

Consequently **every** incoming load at the reservoir gives the same
load $c$ at the end. This proves existence and uniqueness of a closed
scan, as well as the two-scan algorithm. The [Lean proof](lean/Probe.lean)
uses this argument in `return_load` and `unique_closed`.

### Moving the reservoir past one bit

In the actual visit, the reservoir and the front bit exchange places.
Write $(f,x)\mapsto(y,g)$ for the old supply and bit changing to the
emitted bit and new supply. For **every** incoming load $c$, a probe
reading those two places before or after the exchange has the same
outgoing load and the same number of pickups.

| Actual visit | Outgoing probe load | Probe pickups in these two places |
| --- | ---: | ---: |
| $(0,0)\mapsto(0,0)$ | 0 | 0 |
| $(f,0)\mapsto(1,f-1)$ for $f>0$ | $\max(t-1,0)$ | $t$ |
| $(f,1)\mapsto(0,f+1)$ | $\min(k,t+1)$ | $\min(k,t+1)$ |

For the second row, reading the emitted 1 first takes one unit if
there is room. That reduces both the available room and the supply
by one in the reservoir calculation. If there is no room, $t=0$.
For the last row, reading the emitted 0 first opens one place unless
the probe is empty. The new supply is $f+1$, giving the indicated
minimum. This proves the table.

The rest of the word sees precisely its old incoming load. Move the
starting point of the closed scan past $y$ to the new reservoir. This
keeps the same pickup total for the whole circle. Thus **one closed
scan anywhere on a visit cycle suffices**. Transport it around the
cycle. Uniqueness makes its total independent of the chosen state.

### Why the shorter calculation works at a minimum

Let $w$ be a word of minimum weight and $a$ its free supply. We have
$a\ge1$, since with no free twos a 1 must eventually be visited and
release one.

Every prefix of $w$ contains at least as many zeros as ones. Otherwise
processing that prefix from supply $a$ would leave more than $a$ free,
since every 1 releases a two and each 0 costs at most one. The same is
true of every suffix. To see this, undo visits from the back. Undoing
a 1 releases one, and undoing a 0 costs at most one. Either violation
would contradict maximality of $a$.

Start the probe empty just before the reservoir. It enters the word
with $\min(k,a)$. The excess of zeros over ones in the whole word is

$$
n-2r=n-2b+2a\ge 2a-1\ge a.
$$

The load must therefore reach zero. If it ended positive, the suffix
after the last zero load would have more pickups than drops, contradicting
the suffix bound. So the scan closes.

The word pickups equal $C_k$ even though the probe enters with
$\min(k,a)$ instead of zero. Before its first zero load it cannot
reject a 1. Such a rejection would require a prefix with more ones
than zeros, since no drop has been missed yet. A probe started empty
never has a larger load, so it too accepts those ones. Both probes are
empty at the first zero load and agree thereafter. This proves that
the closed total is exactly $E_k$.

## Why the columns form a partition

Compare probes started empty on the word alone, with capacities
$k-1$ and $k$. After any number of bits their loads differ by zero
or one. This follows at once by updating the two loads together.
The difference rises from zero to one precisely when the larger
counter alone accepts a 1. It falls to zero when the larger counter
alone can drop a unit. Thus $C_k-C_{k-1}$ counts the rises.

Now compare this difference with the one for capacities $k$ and $k+1$.
When the higher difference rises, the capacity-$k$ counter is full,
so the lower difference is already one. When the higher difference
falls, the capacity-$k$ counter is empty, so the lower difference is
zero. The lower difference therefore needs a rise before the first
higher rise and another between any two successive higher rises.
This gives

$$
C_k-C_{k-1}\ge C_{k+1}-C_k\ge0.
$$

The extra term $\min(k,a)$ adds one to each of the first $a$ column
heights. They remain nonincreasing. At capacity $a$ the closed scan
through the word follows the actual free supply, starting at $a$.
No 1 can be rejected, since releasing a two at supply $a$ would
contradict maximality. Thus $E_a=a+r=b$. No total can exceed $b$.
There are exactly $a$ positive columns and $b$ boxes, proving the
partition claim. Since $T=V^n$, it holds on every turn cycle too.

## How to make every partition

Write the desired partition as $(a,\ell_2,\ldots,\ell_s)$ with $a$
the largest part. Make the word

$$
0^a\,1^{\ell_2}0^{\ell_2}\cdots 1^{\ell_s}0^{\ell_s}
$$

and fill any remaining positions with zeros. The displayed part has
length $2b-a\le n$. There are $a$ free twos. The first $a$ zeros empty
the probe, and each subsequent block starts and ends with an empty
probe. Hence for every capacity there is a closed scan with total

$$
E_k=\min(k,a)+\sum_{j=2}^s \min(k,\ell_j).
$$

At $k=a$ the total is $b$. If another state on this cycle had supply
$f>a$, its probe could pick up at most $a$ in the reservoir and
$b-f$ from the word, too few. So the constructed word really is at a
minimum. The $k$th column counts exactly the parts at least $k$, as
required. This proves that all partitions occur.

## Where the earlier families fit

At budgets three to five and $n\ge2b-1$, the partitions distinguish
the [three](THREE-TWOS.md), [five](FOUR-TWOS.md) and
[seven](FIVE-TWOS.md) families already counted. For example, here
is the correspondence at budget five.

| Partition | Visible ones at the minimum |
| --- | --- |
| $5$ | None |
| $4+1$ | One |
| $3+2$ | Two adjacent |
| $3+1+1$ | Two separated |
| $2+2+1$ | A pair and a single |
| $2+1+1+1$ | Three separated |
| $1+1+1+1+1$ | Four separated |

The first column height is one plus the number of visible runs, since
a capacity-one counter accepts once per run. Here that height and the
largest part distinguish all seven rows. For the [multiset family](MULTISETS.md)
with separated ones and $a$ free twos, each visible 1 can be picked up
even at capacity one. Its partition is $(a,1,\ldots,1)$ in this range.

At seven twos the opening example shows why we need more information.
The two runs of length two have only one zero between them. The probe
detects how much room that gap frees. Reading the runs individually
loses this information.

## Checks and follow-up

- [Probe.lean](lean/Probe.lean) proves the local exchange table and
  preservation of the set of closed pickup totals in both directions.
  For $n\ge2b-1$, it proves existence and uniqueness of the closed
  reading and invariance of the two-scan total at every legal word.
- [Columns.lean](lean/Columns.lean) checks the inequalities for the
  word pickup counts at every capacity. The arguments connecting the
  two scans at a minimum, identifying the largest part and realising
  all partitions remain written proofs.
- [partitions.py](partitions.py) checks the two words in the opening
  example on their 66-visit cycle. It checks every eligible grid through
  19 pairs, including all minima and all constructed representatives.
  Through 15 pairs it also follows a closed probe at every capacity
  from 1 to $b$ around every cycle and checks the direct calculation
  at every word.
- The [deletion and spacing rule](ELIMINATION.md) now gives the
  periods and multiplicities **within each partition**. At thirteen
  pairs and six twos, the partition $2+2+1+1$ gives two cycles of
  47 turns and six of 94 turns.

This is a working note about the binary exchange rule. It has not been
peer reviewed and makes no claim of priority.
