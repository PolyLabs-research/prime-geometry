# Can the budget predict the shortest repeat?

Eight spare twos give a pattern **360,360 pairs** long. Add one more
two and twice as many partitions can compete. Their combined pattern
takes 2,522,520 pairs to repeat. Yet the longest wait still uses the
same formula every 360,360 pairs. Add one more two and the repeat
falls to **720**.

![At nine twos the winning formula loses a factor of seven. At ten, six differences of squares give the answer.](figures/periods.svg)

There are two ways to predict this from the budget alone.

* When the budget is a triangular number, take the least common
  multiple of a short list of differences of squares.
* For any budget, compare the divisors of the possible winners one
  prime at a time. The [calculator](periods.py) also returns examples
  that rule out every shorter repeat.

## What repeats?

In the [ordered walk](README.md) let $n$ count disjoint pairs and let
$b$ be the number of spare twos when every choice is low. Write
$T_b(n)$ for the largest first return time among the allowed starts.

A **formula period** $R$ means that, for all sufficiently large $n$,
the remainder of $n$ modulo $R$ tells us which polynomial to evaluate
at $n$ to obtain $T_b(n)$. The number of turns keeps growing for
positive budgets. Even a single winning partition can give many
polynomials because its divisor changes.

Let $k$ be the largest integer with $k(k+1)/2\le b$. By the
[growth law](GROWTH.md) and [eventual formula theorem](QUASI.md),
only partitions of $b$ with $k$ distinct part sizes can win eventually.
Each supplies a monic polynomial $F$ of degree $k$ and a periodic
positive integer divisor $d(n)$. On a fixed remainder class the
eventual winner has the smallest divisor. Break a tie by taking the
larger coefficient at the highest power where the numerators differ.

Label each remainder by the winning pair $(F,d)$. Equal pairs give
one label even if supplied by different partitions. Since $F$ is
monic, the leading coefficient of $F/d$ recovers $d$, and hence the
polynomial recovers the label. Any other eventual formula description
must agree with these labels on every common progression. Two
polynomials agreeing at infinitely many widths coincide. Thus the
shortest formula period is exactly the shortest period of this finite
sequence of labels, extended periodically to all widths.

## A direct rule for triangular budgets

**Theorem.** With $b=1+2+\cdots+k$, the shortest eventual formula
period is

$$
\boxed{R_k=\operatorname{lcm}\{i^2-j^2\mid 0\le j\le i-2,\ i\le k\}.}
$$

An empty lcm is one. For ten twos, write down $0,1,4,9,16$.
Subtract pairs of entries, skipping immediate neighbours. The six
differences are $4,8,9,12,15,16$. Their lcm is **720**.

| Twos | Staircase height $k$ | Shortest formula period |
| ---: | ---: | ---: |
| 3 | 2 | 4 |
| 6 | 3 | 72 |
| 10 | 4 | 720 |
| 15 | 5 | 25,200 |
| 21 | 6 | 151,200 |
| 28 | 7 | 11,642,400 |
| 36 | 8 | 302,702,400 |

The [staircase criterion](STAIRCASE-RH.md) studies how these LCMs
grow with height. Lean proves the [prime-power rule](analytic/StairBalanced.lean)
for exponents of at least two at every height, and the
[prime support formula](analytic/StairDiv.lean) for $k\ge3$.
The general minimality argument later in this section is separate.

### How to calculate it without listing the differences

For each prime $p\le k$, take the largest power $p^t\le k$.
Use exponent $2t$ in the answer, adding one exactly when
$(p+1)p^t\le 2k$. Also include each prime $k<p\le 2k-3$ once.

To prove this, write $E=v_p(R_k)$ for the exponent of $p$ in the
lcm. For $e\ge2$ we have

$$
E\ge e\quad\Longleftrightarrow\quad
p^{\lfloor e/2\rfloor}+p^{\lceil e/2\rceil}\le 2k.
$$

Indeed, if $p^e$ divides $(i-j)(i+j)$, split the $e$ powers between
the factors. Their sum $2i$ is at least the sum of the two resulting
powers of $p$. Balancing the exponents minimises that sum. Conversely,
use the half-sum and half-difference of the balanced powers as $i,j$.
These are integers, $i-j\ge2$, and $i^2-j^2=p^e$.

For $p\le k$ the test succeeds at $2t$ and fails at $2t+2$. For
$p>k$ only the factor $i+j\le 2k-2$ can contribute. When $k\ge2$
such a prime is odd, so it is at most $2k-3$. Conversely the indices
$(p+3)/2,(p-3)/2$ work for every prime in this range. The cases
$k=0,1$ have period one.

### Why this period works

For $k\ge2$ the unique top-degree partition is the staircase
$k+(k-1)+\cdots+1$. Its [divisor formula](QUASI.md#the-largest-divisor-needed)
has offsets $k^2-i^2$ and all gaps equal to one. Put
$h_i=n-k^2+i^2$ for $0\le i\le k$. Take $n>k^2$. The divisor $d$ is
the gcd of the products obtained by omitting two adjacent entries.
The extra product omitting only the first entry is redundant.

Fix a prime $p$ and put $x_i=v_p(h_i)$. Then

$$
v_p(d)=\sum_i x_i-\max_{0\le j<k}(x_j+x_{j+1}).
$$

We can replace every $x_i$ by $\min(x_i,E)$ without changing this
difference. Any two entries exceeding $E$ must be adjacent, since
otherwise their difference in the original list would put a higher
power of $p$ in $R_k$. If two exceed $E$, omitting that pair attains
the maximum both before and after capping.

Suppose only $x_i$ exceeds $E$. We show that any adjacent pair
excluding $i$ has sum at most $E$. Write its entries as $y=x_j$ and
$z=x_{j+1}$. If either is zero the claim follows immediately.
Otherwise $p$ is odd since adjacent squares have opposite parity.
Modulo $p$ we have $j\equiv-(j+1)\ne0$ and $i\equiv\pm j$.
As $x_i>y,z$, the differences $i^2-j^2$ and $i^2-(j+1)^2$ have
valuations exactly $y,z$.

When $i\equiv j\pmod p$, $p^y,p^z$ divide $|i-j|,i+j+1$ respectively.
In the other case they divide $i+j,|i-j-1|$. Either pair consists of
positive integers with sum at most $2k+1$. The two powers are odd, so
their sum is at most $2k$. Their half-sum and absolute half-difference
now give indices at least three places apart with square difference
$p^{y+z}$. Hence $y+z\le E$. A largest pair containing $i$ therefore
remains a largest pair after capping, proving the claim.

The capped values depend only on $n$ modulo $p^E$. Combining the
primes proves that $R_k$ is a period of the divisor.

### Why no smaller period works

For every $E>0$ we can find two residues modulo $p^E$ that agree
modulo $p^{E-1}$. One contains the squares of two nonadjacent
indices from $0,\ldots,k$. The other contains no square at all.

* If $E=1$, use the witnessing pair from the lcm and any nonsquare
  modulo $p$. Here $p$ is odd since $4$ occurs for $k\ge2$.
* For $E\ge2$, take the indices from the balanced powers above.
  If $E$ is even their common square residue is zero. Use $p^{E-1}$
  as the empty residue since its valuation is odd.
* For odd $E=2r+1\ge3$ and odd $p$, both squares are divisible by
  $p^{2r}$. Multiply $p^{2r}$ by a nonsquare unit modulo $p$ for
  the empty residue.
* For $p=2$ and $E=2r+1\ge3$, the indices are $3\cdot2^{r-1}$ and
  $2^{r-1}$. The common square residue is $2^{2r-2}$. Use
  $5\cdot2^{2r-2}$ as the empty one, since odd squares are 1 modulo 8.

Choose widths congruent to $k^2$ minus each of these residues.
Changing from the first to the second preserves all capped valuations
below $E$ and decreases every one at $E$. Every product omitting an
adjacent pair retains at least one of the two nonadjacent hits.
Thus the minimum product valuation strictly decreases.

If an eventual shift $t$ had $v_p(t)<E$, some positive multiple of
$t$ would connect the two widths modulo $p^E$, even starting
arbitrarily far out. Their divisor valuations differ, a contradiction.
So every eventual shift is a multiple of $R_k$.

## What Lean proves at ten twos

From **1,441 pairs** onward the unique winning partition is
$4+3+2+1$ and the exact answer is

$$
T_{10}(n)=\frac{n^4-30n^3+253n^2-212n-2880}{d(n)}.
$$

To compute $d(n)$, start with $n-16,n-15,n-12,n-7,n$.
As above, omit two neighbours and multiply the remaining three.
Take the gcd of the four products $g_0,g_1,g_2,g_3$ in order.
There are **36 distinct divisors** in a period.

* [TenForms.lean](lean/TenForms.lean) connects the quotient to the
  walk recurrence. [TenPeriod.lean](lean/TenPeriod.lean) uses
  $5g_0+5g_2=2880+9g_1+g_3$, so $d(n)$ divides 2,880.
  Checking the resulting residues reduces the period to 720.
  Shifts by 360, 240 and 144 all change the divisor at width 720
  and hence at arbitrarily late widths.
* [TenWinner.lean](lean/TenWinner.lean) bounds the other 41 partitions
  by $(n+10)n^2$ for $n\ge40$. The quotient beats this even with
  divisor 2,880 for $n\ge2920$. Below 2,920 and from 1,441 on, using
  the actual divisor leaves just four widths for direct comparison
  against every partition (1,600, 2,160, 2,320 and 2,880).
* At 1,440 pairs the partition $6+3+1$ reaches **1,482,614,717**
  turns. The staircase reaches 1,462,070,053. This proves the cutoff
  is sharp.

[PeriodCheck.lean](lean/PeriodCheck.lean) defines the square-difference
lcm and proves its value is the least eventual divisor period for
both six and ten twos. The proof above for arbitrary $k$ is a written
argument. The general algorithm below is implemented in Python.

## Any budget, one prime at a time

For a nontriangular budget, more than one partition may have top
degree. The [predictor](periods.py) finds the exact formula period
without simulating walks or waiting for the last exception.

1. List just the top-degree partitions, in descending order of their
   monic numerator coefficients, starting at the leading term.
2. For each prime $p\le2b$, build a table. Each row gives the
   $p$-parts of all candidate divisors at one residue. If $p^s$ is
   the largest power at most $2b$, [the common period bound](QUASI.md#a-common-period-for-all-partitions)
   gives a table length of $p^{2s}$. For each candidate we may also
   use the $p$-part of its [own modulus](QUASI.md#the-largest-divisor-needed)
   if smaller. Repeatedly divide a table length by $p$ while the
   shorter block repeats exactly. Keep constant factors too.
3. The product $U$ of the reduced table lengths gives the shortest
   period for **all candidate divisors together**. The Chinese
   remainder theorem lets us choose a row in each table independently.
   Multiply the chosen vectors entry by entry and apply the winner
   rule to get the formula label.
4. Try shortening one table length $q$ to $q/p$. Compare each
   original row with the representative of its class modulo $q/p$.
   Hold all other coordinates fixed. Can **any** choice of those
   coordinates make the two winning labels differ? If so, retain
   this power. Otherwise shorten and repeat. Multiply the surviving
   lengths to get the shortest formula period.

For step 4, a successful reduction gives a well-defined label on the
smaller classes. A failed reduction exhibits two widths equal in all
other coordinates that any further reduction would have to identify.
This proves the test is exact, independently of the order of the
primes. Zero twos have constant answer one and period one.

### How the search avoids a full table

When numerators are distinct, the labels differ exactly when some
candidate wins on the side where its own divisor is strictly smaller
than on the other side. Such a win guarantees different labels.
Conversely, if the winner changes and neither winner has a smaller
divisor on its winning side, the two comparisons force equality
throughout. The fixed tie order then forces the same winner.

For a target candidate, a large ratio of a rival's divisor to the
target's divisor helps the target. At each remaining prime discard
any choice weakly worse in every ratio than another available choice.
Multiply the best remaining ratios for each rival separately. If even
that upper bound cannot win a required comparison, discard the whole
branch. The comparisons use exact integers, including strict ties.
If candidates share a numerator, the code instead compares the winning
labels directly over distinct vectors of local factors.

At 18 twos the eleven reduced tables contain **414 rows in total**.
The shortest period is **7,581,186,526,914,000**. The cost still
depends on the number of competing partitions and combinations of
local factors. The search can be expensive for larger budgets.

### A short check of minimality

Once $R$ is known to work, it suffices to find, for each prime
$p\mid R$, one residue where a shift of $R/p$ changes the label.
Indeed, any eventual period $t$ gives a period $\gcd(R,t)$ everywhere.
Translate far enough by multiples of $R$ and apply the Euclidean
algorithm to the two periods. Every proper divisor of $R$ divides at
least one of the tested shifts.

[LeastPeriod.lean](lean/LeastPeriod.lean) proves this criterion for
any periodic sequence. The calculator prints a failed shift for each
prime with the option **--check**.

## Where a factor of seven goes at nine twos

Here are the candidates in tie-breaking order. Their individual
divisor periods come from the [uncompressed recurrence](period_checks.py).

| Index | Rows | Divisor period |
| ---: | :--- | ---: |
| 0 | 6 + 2 + 1 | 168 |
| 1 | 5 + 3 + 1 | 1,144 |
| 2 | 5 + 2 + 1 + 1 | 585 |
| 3 | 4 + 2 + 2 + 1 | 588 |
| 4 | 3 + 3 + 2 + 1 | 360 |
| 5 | 4 + 3 + 1 + 1 | 637 |
| 6 | 4 + 2 + 1 + 1 + 1 | 420 |
| 7 | 4 + 3 + 2 | 364 |
| 8 | 3 + 2 + 2 + 1 + 1 | 315 |
| 9 | 3 + 2 + 1 + 1 + 1 + 1 | 420 |

Only rows 3 and 5 have periods divisible by 49. Both sometimes win,
for example at residues 47 and 88 respectively. So discarding
partitions that never win would still give the wrong answer.

The 7-part of each of these two divisors is one off multiples of seven,
seven on multiples of seven, and 49 at $n\equiv14\pmod{49}$.
On **every multiple of seven** both lose. To see this, write $d_i$
for the divisor of row $i$ and use the local factors from the gcd
formula.

* Rows 0 and 3 have the same 3-part $\gcd(n,3)$. Their 2-parts in
  order modulo eight are $(32,1,4,1,16,1,4,1)$ and
  $(8,1,4,1,8,1,4,1)$. Row 0 has 7-part one on these widths,
  so $7d_0\le4d_3$.
* Row 5 has $d_5\ge14\gcd(n,13)$. At odd widths $d_0\le3$.
  At even widths $d_1=\gcd(n,143)\le11\gcd(n,13)$.

Consequently the extra factor of seven disappears when we take the
maximum. The joint period 2,522,520 falls to $R=360{,}360$. To
check minimality start at residue zero, where the winning divisor
is 96. For $p=2,3,5,7,11,13$ the divisors at $R/p$ are respectively
48, 60, 26, 24, 13 and 10. All six shifts fail. These are evaluations
of the periodic labels, so residue zero stands for arbitrarily large
multiples of the period.

A full calculation gives 30 distinct winning formulas. Among budgets
**0 through 36**, the only other reductions from the joint period
occur at 26 and 27 twos, each by a factor of three. The [extended survey](LOSSES.md) finds no further
reductions through 105. It also proves that every budget one above
a triangular number keeps the full combined period.

## Reproduce

From the repository root with Python 3.10+ and the pinned Lean toolchain,
run the following.

~~~sh
python3 periods.py 8 9 10 18 21
python3 periods.py 9 10 --check
python3 period_checks.py --full-nine
python3 period_figure.py
cd lean
lake build
lake env leanchecker --fresh PeriodCheck
~~~

The checks compare the two staircase calculations through $k=150$
and independently compute divisor periods through $k=18$. They
also verify the failed shifts for every budget up to 36, check the
two reductions by three with exact rational comparisons, and rebuild
the full 2,522,520-entry table at nine twos with **--full-nine**.
