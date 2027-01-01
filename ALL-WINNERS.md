# Does every leading candidate get a turn at the top?

How many partitions must we keep to predict the longest wait? A
partition that loses at every width can go. At 54 twos [all 300 leading partitions](WINNERS.md)
matter. What happens at the ends of larger rows, where even the last
shared stretch of squares has gone?

**At every budget from 10 through 190 each leading partition wins
strictly on its own infinite progression of widths.** At 189 alone
that means 12,230 different winners. Every one is needed to get the
eventual formula right.

The surprise comes at **26 and 27**. All 36 and 65 candidates win,
respectively, even though the winning formula repeats three times as
often as the full list of divisors.

![At 26, the candidate with four ones has divisor 48 against 112 at all three widths in the first comparison. In the second it changes from 8,748 to 2,916 while a rival has 4.](figures/winning.svg)

At 26 the gold partition is the only one that needs the full factor
$3^5$ in its divisor period. At 405 pairs it wins with
**62,947,539,624,988 turns** against 27,979,984,832,858 for the
runner-up. The divisor comparison is unchanged by either step.
Start at 1,259 pairs and its divisor changes, but it loses
throughout. The
[comparison over all residues](OVERLAP.md) proves it always loses
where that factor matters. Winning somewhere and revealing every
part of your period are different conditions.

**Beyond the survey**, the [proof for several square centres](CENTRES.md)
covers a family of candidates in *every* sufficiently large row,
including the very last budget. In particular, take any fixed number
of repeats, of any sizes that fit, with no raises. They can win against
all rivals. The general question for arbitrary raises and repeats is open.

## The three that never win

Write the budget as $b=k(k+1)/2+r$ with $0\le r\le k$. A leading
partition of $b$ has exactly $k$ different sizes. At width $n$
(the number of pairs) its longest wait is a monic degree-$k$ polynomial $F(n)$
divided by a periodic positive integer $d(n)$. The [formula](QUASI.md)
holds whenever the partition is admissible. On a progression that
fixes all the divisors, a strictly smaller one wins at large widths.
If the minimum is shared, compare the polynomial coefficients from
the top.

Here is the complete count through 190. Each partition is counted
once at its own budget.

| Best possible result | Count | All exceptional partitions, grouped by budget |
|---|---:|---|
| Sole minimum divisor | 113,203 | |
| Wins only by breaking a divisor tie in the eventual formula | 3 | $2\colon (2)$, $5\colon (2,2,1)$, $9\colon (3,2,2,1,1)$ |
| Never wins, even at small widths | 3 | $5\colon (3,2),(2,1,1,1)$, $9\colon (4,2,1,1,1)$ |

For instance at 5 twos and 15 pairs, three partitions have divisor
one. Their numerators are $n^2-3n-8$, $n^2-3n-14$ and $n^2-5n-8$.
The first wins with 172 turns. The second and third are the two
excluded partitions at this budget. The argument for **all** widths
uses these comparisons.

| Excluded partition | At least one of these rivals has a divisor no larger |
|---|---|
| $(3,2)$ | $(3,1,1)$ or $(2,2,1)$ |
| $(2,1,1,1)$ | $(2,2,1)$ |
| $(4,2,1,1,1)$ | $(6,2,1)$ or $(4,2,2,1)$ |

Each listed rival has strictly larger numerator for $n>2b$. For
example the last two differences are $10n^2-62n-72$ and
$2n^2-20n$. Both are positive above 18. The verifier checks this
using polynomial translation and compares all admissible
[partition maxima](growth.py) for $b\le n\le 2b$ at these budgets.

To certify the divisor comparisons, take the vector of divisor
parts of **all** leading candidates at each prime. Collapse repeated
vectors within that prime. Every combination across primes occurs
by the Chinese remainder theorem. At budgets 2, 5 and 9 there are
respectively 2, 24 and 2,016 combinations to check. This also
certifies that the three tie winners can never get a strict
divisor advantage. At every other budget in the survey it suffices
to exhibit a strict win for each candidate.

## Reading the evidence

The [width file](winning-widths.txt) has one line per budget. The
first number is the budget, followed by one width per partition in
[contenders order](periods.py), greatest raw polynomial first.
Zero marks an excluded partition. Indices start at zero within each
budget. For example, line 5 reads

~~~text
5 28 12 15 0 0
~~~

The supplied numbers are representatives. For every nonzero entry
$w$, let $U$ be the combined divisor period at that budget. A
**certified actual winning progression** is

$$
n=w+(20+t)U,\qquad t=0,1,2,\ldots
$$

Twenty is a convenient common shift. No claim of minimality is
needed. The [verifier](winning_checks.py) recomputes $U$ from the
local tables and evaluates the chosen partition's gcd directly.
For rivals it multiplies the local parts, discarding a rival as soon
as its partial product exceeds the target divisor. Any ties must be
with later polynomials, which the verifier also checks have fallen
behind by the shifted width. All raw polynomials within a budget are
distinct in this survey.

To include smaller degrees, put $a=k(2b-k)$. Every leading offset
is at most $2b-k$ and the [product formula](WINNERS.md) gives
$F(n)\ge (n-2b+k)^k\ge n^{k-1}(n-a)$. Every degree-$j$ numerator
is at most $(n+b)n^{j-1}$. For the target divisor $d$, the verifier
checks at the first shifted width that

$$
n\ge4b,\qquad n>a(d+1)+bd,\qquad n>a+2d.
$$

The middle inequality gives $(d+1)(n-a)>d(n+b)$, enough for
every leading rival with larger divisor. The last gives more
than $2n^{k-1}$ turns, enough for every smaller degree. All three
bounds persist with $t$. Thus dropping even one attainable leading
partition changes the actual maximum at infinitely many widths.

## Replay

~~~sh
python3 winning_checks.py --example 26 19
python3 winning_checks.py --example 9 6
python3 winning_checks.py --jobs 4
python3 winning_figure.py
python3 centre_checks.py
python3 centre_figure.py
~~~

The first command verifies the entire budget and prints one
progression. The second checks a never-winner. The full replay
uses the Python standard library and checks all 113,209 entries.
The [multiple-centre proof](CENTRES.md) is independent of the width file.

## One exact winning residue inside every group

There is also an elementary result at **all** heights. Group the
leading candidates by the total $V$ spent on repeats, so the raises
cost $H=r-V$. Within a group take the partition $X$ made entirely
from unit costs. Put

$$
j=H,\qquad a=k^2+2V-j^2.
$$

On the progression $n\equiv a\pmod U$ the unit-cost partition wins
eventually within its group, **except** when $r=k$ and $V=2$.
Then replace the two repeats of size one by a single repeat of
size two. That partition wins instead.

For the proof, every list in the group has the same offset $x_j=a$.
Indeed the raises have ended and $k-j\ge V$. Let $u$ be the number
of repeats of size $k-j$ when $j<k$. Evaluating the divisor at this
formal width gives

$$
d(a)=
\frac{\prod_{i\ne j}|a-x_i|}
{\operatorname{lcm}(2j-1,\,2j+1+2u)} .
$$

Use 1 for the left argument when $j=0$ and for the right when
$j=k$. To see the formula, every nonzero omission product must
omit $x_j$. When omitting a neighbour as well, the corresponding
size gap cancels from the distance to that neighbour, leaving just
its odd step multiplier in the denominator. The left step has no
active repeats. Taking the gcd replaces the denominators by their
lcm. At $j=0$ omitting just the first entry adds the full product,
which leaves that gcd unchanged.

Relative to $X$, every other way of spending $H$ moves offsets on
the left weakly up. At index zero the raise correction is
$2H$ minus the number of raises, strictly greater for any nonunit
raise. At the other left positions the unit correction is already
zero. Every other way of spending $V$ moves offsets on the right
weakly down, since each repeat $d$ contributes $2\min(d,k-i)$.
The drop at $k-1$ is strict for any nonunit repeat, provided that
position is on the right. Thus the numerator product of distances
grows strictly for any rival.

The only denominator change possible is at $r=k$, $V\ge2$, for
a single repeat of size $V$. Then the right multiplier changes
from $2j+1$ to $2j+3$. Both are coprime to the odd left multiplier
when present. The distance to $x_{j+1}$ grows in exactly this
ratio and cancels the increase. If $V\ge3$ the strict change at
$k-1$ remains. If $V=2$ and the raises are all units, only that
adjacent distance changes. This is the sole tie.

In that tie the new list lowers $x_{k-1}$ by two, leaving every
other offset and all gaps fixed. By the
[column recurrence](WINNERS.md#a-single-offset-decides-the-first-win)
its raw polynomial increases by $2nF_{k-2}(n)$, positive at large
widths. This explains the switch. The two unit-cost partitions
which lose this tie at heights two and three are precisely
$(2,1,1,1)$ and $(4,2,1,1,1)$ from the never-winning table.
At heights four through eighteen both sides have **strict** wins
at other residues.

The [group check](centre_checks.py) verifies the identity and
comparisons through height 18. Across 1,329 groups there are
111,862 strict comparisons and 17 ties. This argument compares
members of one group only. It leaves the other groups free to beat
its winner. To check these results and the examples in the
[multiple-centre argument](CENTRES.md), run
`python3 centre_checks.py`.
