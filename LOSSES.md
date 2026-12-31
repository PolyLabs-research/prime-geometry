# When does the winning formula repeat sooner?

Suppose we can predict the repeat length of every formula that might
win. Do we really need their entire combined period to answer a single
question, **how long can the slowest first return take?**

At nine twos the answer is no. Only two candidates need the extra
factor of seven, and both lose wherever it matters. At 43 twos only
one candidate needs the extra factor of five. This time it wins just
where it needs to. Counting the candidates misses the distinction.

![The first 105 budgets grouped by triangular number. The only reductions occur at nine, twenty-six and twenty-seven.](figures/losses.svg)

**One infinite column is settled.** Give the [ordered walk](README.md)
one more two than a triangular budget. At 2, 4, 7, 11, 16, 22, 29, …
the winning formula always needs the full combined period. This holds
for every row, however large.

The gold squares are a separate computational result. Out of the first
105 positive budgets, the only reductions are 9 by a factor of seven,
and 26 and 27 each by a factor of three. The
[table](losses.csv) includes examples that rule out shorter periods.
Whether any more gold squares occur beyond 105 remains open here.

**Follow-up.** The [extension through 120](BAND.md) finds no new
examples and gives a written proof for a growing interval above each
sufficiently large triangular number.

## The test for a disappearing factor

Let $n$ be the number of pairs and $b$ the supply of twos when all
choices are low. For large $n$ the [longest return](QUASI.md) is the
largest of a finite list of formulas $F_i(n)/d_i(n)$. Keep just the
partitions with the largest possible number of distinct part sizes.
The numerators are monic of the same degree. Each divisor is periodic.

Write $U$ for the lcm of the individual divisor periods and $R$ for
the shortest period of the winning **formula**. It is the choice of
polynomial that repeats as we add pairs. We still evaluate it at the
new width to get the number of turns. The [label argument](PERIODS.md#what-repeats)
shows that $R$ divides $U$.

Rank distinct numerators by descending coefficients, starting at the
highest degree. Within any group with the same numerator use its
smallest divisor. The winner has the smallest divisor overall, with
the earlier rank winning ties. A label consists of the rank and the
winning divisor.

Take a prime $p$ dividing $U$ and compare widths $n$ and $m=n+U/p$.
Suppose $i$ wins at $n$ and $j$ wins at $m$. The labels differ exactly
when

$$
d_i(n)<d_i(m)\quad\text{or}\quad d_j(m)<d_j(n).
$$

Indeed, if both inequalities fail, the winning comparisons give

$$
d_i(n)\le d_j(n)\le d_j(m)\le d_i(m)\le d_i(n).
$$

All are equal and the tie rule forces the same rank. Conversely,
identical labels preclude either strict inequality.

Thus **a factor of $p$ disappears exactly when no such comparison
changes the label**. One successful comparison certifies that the
entire power of $p$ in $U$ is needed. Testing all prime divisors
suffices by the [minimality criterion](PERIODS.md#a-short-check-of-minimality).
[Visibility.lean](lean/Visibility.lean) proves the comparison, the
criterion for a hidden shift and the conclusion that every eventual
period is a multiple of $U$ when all these changes are witnessed.

## Why a lone candidate sometimes matters

The shift $U/p$ changes only the $p$-parts of the divisors. It cycles
through the $p$ possible lifts of a residue modulo the next smaller
power of $p$. At each of the following budgets exactly one candidate
has a changing $p$-part on exactly one such residue. The other
candidates keep their entire divisors.

| Budget | Candidate index | Widths affected | Possible local factors | Full power needed? |
| ---: | ---: | --- | ---: | :--- |
| 26 | 19 | 44 modulo 81 | 729 or 2,187 | No, 243 reduces to 81 |
| 27 | 41 | 46 modulo 81 | 729 or 2,187 | No, 243 reduces to 81 |
| 43 | 98 | 75 modulo 125 | 3,125 or 15,625 | Yes, 625 |
| 44 | 144 | 75 modulo 125 | 3,125 or 15,625 | Yes, 625 |

Indices start at zero in coefficient order. At **43 twos**, use the
residue saved for $p=5$ in the [table](losses.csv). The candidate
$9+7+6+5+4+3+2+2+1+1+1+1+1$ has divisor 25,000 and its nearest rival
has 55,000. After the shift the candidate has 125,000 and its rival
still has 55,000. The winner changes. At 44 twos the corresponding
numbers are 75,000, 109,760 and 375,000.

At **26 and 27 twos**, even on the cheaper side, someone always beats
the candidate. To check this it suffices to consider five rivals in
each case. For each prime choose a residue, restricting the 3-part
to the affected class. For each of the five rivals take the ratio of
its local divisor to the target's. Remove choices weakly worse for
the target in every ratio. Multiply the remaining vectors across
primes, take the smallest rival ratio in each product and then take
the largest of these minima.

| Budget | Rival indices | Combinations | Largest minimum ratio |
| ---: | --- | ---: | ---: |
| 26 | 1, 13, 16, 20, 27 | 600 | $620/729$ |
| 27 | 0, 5, 15, 32, 33 | 1,152 | $7163/7290$ |

Both fractions are strictly below one. The [exact rational checks](period_checks.py)
therefore certify that the shift is invisible. At nine twos two
candidates change together. The [short comparison at nine](PERIODS.md#where-a-factor-of-seven-goes-at-nine-twos)
covers both.

## One above a triangular budget

**Theorem.** For every $k\ge1$ and $b=k(k+1)/2+1$ we have $R=U$.

The [growth law](GROWTH.md) requires $k$ distinct part sizes. Starting
from $k,k-1,\ldots,1$, we can increase the largest part or repeat the
smallest. These give the only candidates, $A$ and $B$. For instance
at eleven twos they are $5+3+2+1$ and $4+3+2+1+1$. The coefficient
of degree $k-1$ in $F_A$ exceeds that in $F_B$ by $2k-1$, by the
[raw recurrence](QUASI.md#one-step-per-distinct-row-size). In
particular their labels are distinct.

We first give the idea. Pick a prime whose full power appears in one
candidate's period. Look where that candidate's local divisor changes.
We will choose the other prime residues to make the candidate win on
the cheaper side. Then the comparison test shows that this power
survives in the answer.

### A sufficient comparison

Write $[d]_p=p^{v_p(d)}$ for the $p$-part of a positive integer.
Call the changing candidate $X$ and its rival $Y$. Suppose $[d_X]_p$
is at most $C$ on the cheaper side. It suffices to arrange

$$
\prod_{q\ne p}\frac{[d_Y]_q}{[d_X]_q}>C.
$$

The rival's $p$-part is at least one. Multiplication therefore gives
$d_X<d_Y$ on that side. The Chinese remainder theorem lets us choose
the other prime residues independently, and the shift $U/p$ preserves
all of them. Either orientation of the comparison works.
The arithmetic implication is formalised as
**ratio_forces_change** in [Visibility.lean](lean/Visibility.lean).

### Two lists from the budget

Set $z=n-k^2$. Substituting the partitions in the
[divisor formula](QUASI.md#the-largest-divisor-needed) gives these
lists of factors $h_0,\ldots,h_k$.

$$
\begin{aligned}
A&:\quad z-1,\ z+1^2,\ z+2^2,\ldots,z+k^2,\\
B&:\quad z-2+0^2,\ z-2+1^2,\ldots,z-2+(k-1)^2,\ z+k^2.
\end{aligned}
$$

The first entry of $A$ and last entry of $B$ are exceptional. The
remaining entries are the regular ones. The divisor is the gcd of
the product omitting entry zero and the products omitting consecutive
pairs. Multiply the product omitting the first pair in $A$ by two.
All other weights are one.

At any odd prime where we simply want $[d_X]_q=1$, choose $-z$ for
$X=A$ or $2-z$ for $X=B$ to be a nonsquare modulo $q$. No regular
factor vanishes modulo $q$ and we can omit the exceptional entry.
This lets us ignore all unused odd primes.

### The cost of the changing prime

For $k\ge2$ we have the uniform bound

$$
[d_X]_p\le 2(k^2+2)\,4^k\le 3k^2\,4^k.
$$

Take a sufficiently large width in the given class so all factors
are positive. Choose a regular index $i$ maximising $v_p(h_i)$
among regular indices. Every other regular valuation at $j$ is at
most $v_p(|i^2-j^2|)$. The product of these distances divides
$(2k)!$. Indeed, including all $0\le j\le k$ except $i$ gives
$(k!)^2$ for $i=0$ and $(k-i)!(k+i)!/2$ otherwise.

Of $h_i$ and the exceptional factor, omit the one with larger
valuation using an adjacent pair. The other has $p$-part at most
$k^2+2$ because their nonzero difference has absolute value at most
that much. The weight costs at most two. Finally
$v_p((2k)!)\le 2k/(p-1)$ by summing the counts of multiples of
successive powers of $p$, and $p\le2^{p-1}$. This gives the bound.

### Making the other candidate expensive

For large $k$ use the first two of $2,3,5$ different from $p$.
For either chosen prime $q$, put $t=\lfloor\log_q k\rfloor$.
We can arrange

$$
\frac{[d_Y]_q}{[d_X]_q}
\ \ge\ q^{2(v_q(k!)-t)}
\begin{cases}
2^{-\lfloor k/2\rfloor} & q=2,\\
1 & q=3,5 .
\end{cases}
$$

We may evaluate divisors at formal widths and then translate each
choice into a residue of a sufficiently large width.

* To make $A$ expensive, use $z=0$. Its regular entries are the
  squares $1^2,\ldots,k^2$. An adjacent omission loses at most one
  multiple of $q$, costing at most $2t$ in the exponent. For $B$,
  omit the last two entries. The remaining $i^2-2$ are units at
  3 and 5, and at 2 each even index costs just one power of two.
* To make $B$ expensive at 2 or 5, use $z=2$. Its first entry is
  zero, so every nonzero product includes at least the regular
  squares $2^2,\ldots,(k-1)^2$. Their valuation is at least
  $2(v_q(k!)-t)$. In $A$ omit the first entry. The remaining
  $i^2+2$ are units at 5, and at 2 only even indices contribute,
  once each.
* To make $B$ expensive at 3, use $z=1$. Its entry at index one
  vanishes. Every nonzero product contains
  $\prod_{i=3}^{k-1}(i^2-1)=(k-2)!k!/6$. Only one of $k-1,k$ can
  be divisible by three, so the valuation is at least
  $2v_3(k!)-t-1\ge2(v_3(k!)-t)$ for $k\ge3$.
  In $A$ omit the first entry, leaving only units modulo three.

The base-$q$ digit sum of $k$ is at most $(q-1)(t+1)$. The factorial
valuation formula therefore gives $v_q(k!)\ge k/(q-1)-t-1$.
The three respective lower bounds above are at least

$$
\frac{(2^{3/2})^k}{4k^4},\qquad
\frac{3^k}{9k^4},\qquad
\frac{(\sqrt5)^k}{25k^4}.
$$

Any two multiply to more than $6^k/(225k^8)$. This exceeds the
cost $3k^2 4^k$ for every $k\ge144$. Indeed
$(3/2)^{144}>675\cdot144^{10}$ and
$(145/144)^{10}<3/2$, so the inequality persists by induction.

### The finite part of the proof

For $2\le k\le143$ the [exact checker](loss_checks.py) uses the same
comparison with a sharper bound. Let $M_X$ be the lcm of $d_X(c)$
over its offsets $c$, the widths where a listed factor vanishes.
Every divisor divides $M_X$ by the [offset argument](QUASI.md#the-largest-divisor-needed).
At a change the cheaper $p$-part is therefore at most $[M_X]_p/p$.

For each prime $q\le31$ take the best ratio $[d_Y]_q/[d_X]_q$ at
either list's offsets or widths 0 through 5. Multiply these ratios,
leaving out $p$. The checker verifies that this product strictly
beats $[M_X]_p/p$ for both targets and every prime dividing $M_X$.
The choices use only integer arithmetic and exact fractions. At
$k=1$ the divisors are $\gcd(n,2)$ and one, with $A$ winning the
ties, so the period is two.

This completes the proof. Each prime power in $U$ survives. Thus
the budget gives the answer using only the two divisor lists, with
no search over winners. The all-$k$ result combines the written
argument and the finite calculation. A full Lean formalisation of
the bounds and the finite calculation remains open.

## Computing the combined period

[divisor_periods.py](divisor_periods.py) computes individual divisor
periods directly from the offsets. For a prime $p$ start with all
widths in a single class. Split a class modulo $p^a$ into its children
modulo $p^{a+1}$, keeping track of which offsets lie in each child.

* In a child containing no offset, each $v_p(n-c_i)$ is constant
  and as small as it can be anywhere in the parent. All empty
  children therefore give one common lower bound on $[d]_p$.
* An upper bound is the largest $[d(c_i)]_p$ among offsets in the
  parent. For each width, choose the offset closest in the sense of
  divisibility by powers of $p$ and use the
  [offset argument](QUASI.md#the-largest-divisor-needed).
* If the bounds meet, stop. Otherwise split only occupied children.
  The [known prime-power period bound](QUASI.md#a-common-period-for-all-partitions)
  limits the depth.

A nonconstant parent modulo $p^a$ proves the required local period is
at least $p^{a+1}$. Conversely, if every class at a depth is constant,
that depth suffices. This finds the exact period even when some
branches of the tree stop much earlier than others.

For more than two candidates the [predictor](periods.py) first tries
to find witnesses cheaply. It tries small residues, then changes one
prime residue at a time to improve the worst comparisons for a target.
These attempts can only establish that a factor survives. When they
fail, the [exhaustive comparison](PERIODS.md#how-the-search-avoids-a-full-table)
still decides the question.

## Reproduce

The [survey](losses.csv) records the budget, number of top-degree
candidates, combined period $U$, winning period $R$ and ratio $U/R$.
In the last column an entry **p=r** means the labels at residues $r$
and $r+R/p$ differ. For a prime dividing $R$ with no entry, use $r=0$.
All such comparisons refer to the periodic extension of the eventual
formulas, so the examples apply at arbitrarily large widths.

From the repository root run the following with Python 3.10+ and the
pinned Lean toolchain.

~~~sh
python3 periods.py 2 4 7 11 16 22 29
python3 periods.py 9 26 27 43 44 --check
python3 loss_checks.py --theorem-only
python3 loss_checks.py
python3 loss_figure.py
cd lean
lake build
lake env leanchecker --fresh Visibility
~~~

The full checker verifies the finite part of the theorem, compares
the new divisor calculation with complete prime-power tables through
28 twos and checks all 2,193 failed shifts in the survey using the
original column recurrence. It separately verifies the three
reductions. The search can find different valid examples from the
ones saved in the table.
