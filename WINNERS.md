# Do four cost types recover the winning formula?

At **54 twos and 149 pairs**, the longest wait is
**31,507,293,997,913,324 turns**. Keep only candidates with up to
four types and the best available wait falls to
**21,162,455,273,182,730**. Both formulas have precisely the same
shortest repeat. Knowing the length of the repeat leaves nearly a third
of the answer missing at this width.

![Of 300 winning candidates at 54 twos, two need five cost types. At 149 and 256 pairs those two win with smaller divisors than any four-type list.](figures/winners.svg)

**54 is the first budget where four types fail.** Every one of the
300 leading candidates at this budget is the unique winning partition
at some width, and again at infinitely many larger widths. So even
dropping a single candidate changes the formula somewhere.

There is also a general answer. **No fixed limit on the number of
types works for all budgets.** The [argument below](#why-no-fixed-limit-works)
uses the stronger conclusion of our earlier work on which candidates
can win. This is a statement about selecting a subset of the original
candidates. It leaves open the possibility of a different way to
calculate the answer.

[Explore all 300 winners offline](winners-54.html) · [Width data](winners-54.csv)
· [Recheck the comparisons](winner_checks.py) · [Two examples in Lean](lean/FiveTypes.lean)

## What the period leaves out

In the [prime-pair walk](README.md), $n$ is the number of pairs
and $b$ counts spare twos. We seek the longest first return among
all legal starts. Write $b=k(k+1)/2+r$, with $0\le r\le k$.
The candidates that can win at arbitrarily large widths are among
the partitions with $k$ distinct sizes. Each supplies a
[monic degree-$k$ polynomial](QUASI.md) $F_X$ and a periodic
positive integer $d_X(n)$. Its longest wait is $F_X(n)/d_X(n)$.

The combined period $U$ is the least common multiple of all these
divisor periods. Along $n,n+U,n+2U,\ldots$ the denominators are
fixed. The smallest denominator gives the largest leading coefficient
and wins eventually. Ties are decided by the first unequal coefficient,
reading downwards from the highest degree.

[Four types suffice for $U$](FOUR.md) because each required prime
power can come from a different candidate. To preserve a maximum,
a retained candidate must match the winning value at the **same
width**. At 54 even the shortest periods of the two winning formulas
agree, although their values differ.

## The two missing candidates

Starting from $9,8,7,6,5,4,3,2,1$ costs 45. A raise of size $a$
adds one to the first $a$ sizes. A repeat of size $d$ adds a copy
of part $d$. Each size counts once in each of the two lists, however
often used. The [cost representation](CORE.md#why-the-cutoffs-are-exact)
accounts for every leading partition exactly once up to order.

Five different types cost at least $(1+2+3)+(1+2)=9$. This
requires $k\ge9$, so the first possible budget is $45+9=54$.
At that budget the two lists must split the five types three and
two, with no cost to spare. Here are the only possibilities.

| Candidate | Raises | Repeats | Partition |
|---|---|---|---|
| A | 1, 2, 3 | 1, 2 | 12, 10, 8, 6, 5, 4, 3, 2, 2, 1, 1 |
| B | 1, 2 | 1, 2, 3 | 11, 9, 7, 6, 5, 4, 3, 3, 2, 2, 1, 1 |

The numbers of candidates using one through five types are
6, 78, 160, 54 and 2 respectively.

| Pairs | Winner | Divisors, full / restricted | Longest wait | Best with four types |
|---:|---|---:|---:|---:|
| 109 | A | 4 / 4 | 221,389,580,948,332 | 216,371,448,404,954 |
| 149 | A | 12 / 16 | 31,507,293,997,913,324 | 21,162,455,273,182,730 |
| 256 | B | 32 / 48 | 13,014,696,338,979,739,643 | 9,556,446,028,774,798,303 |

These are actual waits. Each winning partition and each best
retained partition in the table keeps winning its comparison
after adding any nonnegative multiple of $U$. The waits themselves
grow. In particular the two strict divisor wins give different
leading coefficients even in the eventual formulas.

### A single offset decides the first win

The first two lists to compare at 109 have identical raises. A
uses repeats 1 and 2. The best retained list uses three repeats
of size 1. Their size gaps are equal. Just one offset moves.

| List | Offsets at positions 0 through 7 | Position 8 | Position 9 |
|---|---|---:|---:|
| A | 96, 94, 88, 78, 71, 62, 51, 38 | **21** | 0 |
| Retained | 96, 94, 88, 78, 71, 62, 51, 38 | **23** | 0 |

Only those two divisors tie at the minimum of four. Starting
with $F_0=1$, use the [column recurrence](QUASI.md#one-step-per-distinct-row-size)
with zero-based offsets $x_i$ and size gaps $g_i$,

$$
F_{i+1}=(n-x_{i+1})F_i+g_i\prod_{j<i}(n-x_j).
$$

Moving 23 to 21 adds $2F_7$ at step eight and **$2nF_7$** at
step nine. This is positive at 109 and stays positive on the
whole progression. A and B require $n>96$ and $n>97$ to fit,
respectively. At every width 97 through 108 a retained leading
candidate already beats every admissible five-type candidate.
This proves 109 is the earliest actual five-type win. Among widths
from 109 onward, 149 is the first with a strictly smaller divisor
than every retained list.

### The shortest periods still agree

For both the 300 candidates and the 298 retained ones we obtain

~~~
U = 3616332576237580799766034493022933379130469903720000
~~~

The [local calculation](divisor_periods.py) gives the same combined
period for both sets. For each of its 25 prime factors $p$, take the
width saved at budget 54 in [the original survey](losses.csv),
using zero when omitted. Recompute the two minima at that residue
and at its shift by $U/p$. **Each minimum changes in all 25 tests.**
These are residues of the periodic divisors, so a small or zero
representative is legitimate. The [prime shift test](lean/LeastPeriod.lean)
makes $U$ the least period of each minimum. The leading coefficient
of the eventual winning polynomial is the reciprocal of this minimum.
Hence both formulas have least period $U$ as well.

## All 300 win strictly

The [certificate table](winners-54.csv) supplies one width per
candidate. The largest supplied width is 16,790,976. They need
not be the earliest. Trial searches used approximate comparisons
of local divisor contributions to find widths. Verification is
entirely by integer arithmetic.

Each row is checked against the complete set of leading partitions.
The verifier calculates the numerator and divisor in two ways,
by individual columns and by grouping equal columns. It checks
the exact smallest divisor $d$ and the next one $e>d$. We can
then bound all further widths in the same progression.

For a partition with $t$ distinct sizes, unrolling the recurrence
gives the raw numerator

$$
F(n)=\prod_{i=1}^t(n-x_i)
 +\sum_{j=0}^{t-1}g_j\prod_{i\notin\{j,j+1\}}(n-x_i),
$$

where the second product ranges over $0\le i\le t$. Since
$\sum g_j\le54$, this is at most $(n+54)n^{t-1}$ at admissible
widths. The leading lists have $t=9$ and all offsets at most
$9^2+2\cdot9=99$. Their numerators are at least
$(n-99)^9\ge n^8(n-891)$ for $n\ge99$.

For all 298 candidates with up to four types the supplied widths
satisfy

$$
e(n-891)>d(n+54),\qquad n-891>2d.
$$

The first inequality beats all other leading lists, the second
beats $(n+54)n^7$, the bound for every smaller degree. Both
persist as $n$ increases with $d,e$ fixed. The next section covers
the two five-type candidates at their smaller widths. Thus each
supplied width starts an infinite progression of unique wins. This shows
why period comparison alone would miss the need for **all 300**.

### Checking the three small widths

For the table at 109, 149 and 256, use a tighter bound. With $t$
distinct positive sizes $s_0>\cdots>s_{t-1}$, put $s_t=0$. Then

$$
x_i\ge(2i+1)s_i+2\sum_{j>i}s_j\ge t^2-i^2.
$$

Also $s_0\le54-t(t-1)/2$. In each product omitting two factors,
the largest possible product comes from dropping the first two.
Consequently

$$
F(n)\le(n-x_1+s_0)\prod_{i=2}^t(n-x_i).
$$

Use the preceding lower bounds on offsets and upper bound on
$s_0$. For odd widths and $t=8$ we can improve further. If $o$
distinct sizes are odd, at least $o$ factors $n-x_i$ are even.
The [saving at two](HALF.md#powers-of-two-within-the-list) cannot
exceed the largest individual valuation, since
$\nu_2(g_j)=\nu_2(x_j-x_{j+1})$. Hence $2^{o-1}$ divides the
divisor. Seven distinct even sizes alone cost 56. For $o\ge3$
divide the bound by four. For $o=2$ divide by two and use the
componentwise smallest possible sizes $12,10,8,6,4,3,2,1$,
giving $s_0\le20$ and offset lower bounds
$80,78,72,62,48,39,28,15,0$.

The [verifier](winner_checks.py) compares both winners in each
row against their leading rivals and these lower-degree bounds.
After cross multiplication, substituting $n=n_0+x$ gives a
positive constant term and nonnegative higher coefficients.
This proves strict dominance on the full progression since $U$
is even. It also reconstructs legal starting words and verifies
their first returns by [deletion layers](ELIMINATION.md).

## Why no fixed limit works

For $t$ types split as $a$ raises and $t-a$ repeats, the minimum
cost is the sum of two triangular numbers. It is smallest when
the counts differ by at most one. At that split the price is

$$
L(t)=\left\lfloor\frac{(t+1)^2}{4}\right\rfloor.
$$

Use the first positive sizes in each list and put any extra cost
into copies of a unit already present. Thus for surplus $r$ the
largest possible type count is exactly

$$
m(r)=\lfloor\sqrt{4r+3}\rfloor-1.
$$

The [earlier range argument](RANGE.md#the-result-and-its-limits)
proves more than equality of periods. For all sufficiently large
$k$ and $0\le r\le k^{0.51}$, every leading candidate can be
made to have a strictly smaller divisor than all its rivals on
some progression. One can reserve the prime two as
[explained here](ROOTS.md#several-divisors-per-winning-partition).
The strict leading coefficient advantage makes each candidate
indispensable, even without assuming distinct raw numerators.

**Therefore the least sufficient type limit for the winning formula
is exactly $m(r)$ throughout that range.** For any proposed fixed
cap $t$, take $r=L(t+1)$ and let $k$ grow. Eventually a candidate
using $t+1$ types wins strictly. Even the earlier
[narrower result](BAND.md#what-has-to-be-shown) suffices for this
fixed-surplus conclusion. Neither argument gives a practical
starting height. The result at 54 is independent of those estimates.

A [separate proof using the roots of the numerators](ROOTS.md)
shows that distinct leading partitions have distinct raw numerators
for every $k\ge400$, including the last budget of a row.
It gives a lower bound on how many different polynomials occur
in the winning formula in the range above. Whether every candidate
also wins for **every** sufficiently large height at $r=k$ remains
open. The example at 54 lies exactly at that boundary.

The [follow-up survey](ALL-WINNERS.md) finds strict wins for every
leading candidate at budgets 10 through 190. The
[multiple-centre proof](CENTRES.md) gives a growing lower bound
on the number of winners at the last budget of every sufficiently
large row.

## Replay and proof status

~~~sh
python3 winner_checks.py
python3 winner_figure.py
python3 root_checks.py
cd lean
lake build
lake env leanchecker --fresh FiveTypes
lake env leanchecker --fresh TypeBudget
~~~

[FiveTypes.lean](lean/FiveTypes.lean) checks the normalized lists,
the exclusions below surplus nine and the two strict divisor minima
at 149 and 256. [TypeBudget.lean](lean/TypeBudget.lean) proves the
price formula, attainability and the conditional implication from
strict wins to a necessary type limit. The comparison with the
original walk, all 300 width certificates, the period tests, the
root argument and the asymptotic existence of strict wins use
written proofs or finite calculations outside these modules.
The new proofs await independent review.
