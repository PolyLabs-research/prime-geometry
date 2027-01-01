# How much of the geometry identifies two raises and two repeats?

Imagine two staircases that use the same number of twos. You can
read the numbers in their offset lists, one position at a time.
How many readings do you need to tell whether they represent the
same partition?

**Five always suffice** when the proposed partition has two raises
and two repeats. For a whole family of targets, **five are necessary**.
The rival can have any number of raises and repeats.

![Five rivals of the split with raises 4 and 6 and repeats 6 and 4. Each changes a disjoint group of offsets. The five highlighted positions detect all five changes.](figures/paired.svg)

Here the staircase $20,19,\ldots,1$ costs 210 twos. Raise the four
largest sizes by one, then the six largest by one. Add extra copies
of six and four. The total is **230 twos**. Numbering from zero,
read these five entries of the offset list.

| Position | 3 | 4 | 6 | 15 | 19 |
|---|---:|---:|---:|---:|---:|
| Offset | 429 | 415 | 384 | 193 | 43 |

Agreement at these positions rules out all 24,841 other leading
partitions. Each rival in the picture changes a different set
of positions. Four readings must miss at least one of the rows,
whatever positions we choose.

There are two more questions. Can divisibility alone single out
the target? Can it actually give the longest wait? We give two
exact examples and a general written argument for large costs.

## 1. Five readings and a sharp lower bound

Write the budget as $m=k(k+1)/2+r$ with $0\le r\le k$.
The target $X$ has [raise and repeat lists](CORE.md)

$$
[a,b],\quad [d,e],\qquad 1\le a\le b,\quad 1\le e\le d,\quad a+b+d+e=r.
$$

A raise of size $a$ increases the largest $a$ distinct sizes by
one. A repeat adds one extra copy. The order of costs in each
list does not matter. The offsets $x_0,\ldots,x_k$ are the
constants in the factors $n-x_i$ used to compute the divisor
at pair count $n$.

Let $K=k^2+2r$, $c=k-r$, $t=k-d$ and $s=k-e$. On each stretch,
subtract the square of the indicated index from the centre.

| Positions | Centre | Square index | Length |
|---|---|---|---:|
| $[0,a)$ | $A=K-2$ | $i$ | $a$ |
| $[a,b)$ | $B=K-2a-1$ | $i$ | $b-a$ |
| $[b,t)$ | $M=k^2+2(d+e)$ | $i$ | $a+e+c$ |
| $[t,s)$ | $C=(k+1)^2+2e$ | $i+1$ | $d-e$ |
| $[s,k)$ | $D=(k+2)^2$ | $i+2$ | $e$ |

The last rule also gives the common zero at $k$. When either
pair is equal, one stretch disappears. Both can disappear at once.
[Paired.lean](lean/Paired.lean) proves the centre formula and
identification using the canonical centres. We can get by with
the raw offsets alone.

### Which entries to read

For a proposed target, compare its offsets with a rival's at

$$
a-1,\quad a,\quad b,\quad
\begin{cases} k-d+1 & d>e,\\ k-d & d=e,\end{cases}
\qquad k-1.
$$

These positions depend on the proposed target. They may coincide.

* **The first three** recover the two raises. At $b$ the value
  $x_b+b^2=k^2+2(d+e)$ is strictly below $k^2+2(k-b)$.
  An active repeat would contribute at least $2(k-b)$ above
  $k^2$, even after subtracting the shift of the square.
  Thus the rival's first three readings are all unshifted.
  The [upper-centre argument](DOUBLE.md#1-four-square-stretches-and-a-missing-clue)
  recovers both raises and the total repeat cost $d+e$.
* **The last reading** counts the repeats. For positive total
  repeat cost, $x_{k-1}=2k-1+2\,(\text{number of repeats})$.
  Hence the rival also has two.
* **The remaining reading** recovers the individual repeats.
  Write $h=k-i$. At this late position the raises have ended,
  so $x_i+i^2-k^2$ is twice the sum of the two repeat sizes
  each capped at $h$. If $d>e$, cap at $d-1$. Exactly one
  unit is lost from the known total, forcing the larger repeat
  to be $d$. If $d=e$, cap at $d$. No unit is lost, forcing
  both repeats to equal $d$.

[PairedOffsets.lean](lean/PairedOffsets.lean) proves this test
against arbitrary positive cost lists of the same budget.
No separation or large-height hypothesis is needed.

### Why fewer readings cannot work in general

Suppose $a,e\ge2$, $b\ge a+2$ and $d\ge e+2$. Each of the five
changes below preserves the budget. The [offset identity](lean/SquareOffsets.lean)
shows that a change can affect only the indicated positions.

| Rival raises | Rival repeats | Where offsets can change |
|---|---|---|
| $[1,a-1,b]$ | $[d,e]$ | $0\le i<a$ |
| $[a+1,b-1]$ | $[d,e]$ | $a\le i<b$ |
| $[a,b+1]$ | $[d-1,e]$ | $b\le i\le k-d$ |
| $[a,b]$ | $[d-1,e+1]$ | $k-d<i<k-e$ |
| $[a,b]$ | $[d,e-1,1]$ | $k-e<i<k$ |

These regions are disjoint. Any set of identifying positions
must meet all five. [PairedSharp.lean](lean/PairedSharp.lean) proves
necessity and sufficiency. Equal raises illustrate why the hypotheses
matter. When $a=b$ the readings at $a$ and $b$ are the same.

## 2. How many prime tests are needed?

Now work only within the family of two raises and two repeats at
a fixed budget. A test keeps a split when its divisor avoids the
chosen prime. We can choose the primes and the pair count. We
ask how many such tests can isolate the specified target.
This question concerns the divisor at a width, whereas section 1
compares offsets position by position.

### Two examples where the target also wins

At **230 twos** take raises $5,5$ and repeats $5,5$. At **252 twos**
keep the raises and use repeats $6,5$. Here are the respective
pair counts.

~~~text
72400934821638644484477305972021192348137
10378333534658905022540816384705243043476
~~~

| Budget | Pair count modulo the product | Primes in order | Surviving splits after each test |
|---|---|---|---|
| 230 | 1,089,292 modulo 24,781,393 | 7, 13, 17, 83, 193 | 285 → 59 → 23 → 9 → 2 → 1 |
| 252 | 411 modulo 665 | 5, 7, 19 | 330 → 30 → 5 → 1 |

Both lengths are optimal. The [exhaustive check](paired_example.py)
gives these minima over **all pair counts**, conditional on keeping
the target. Different columns may use different primes and counts.

| Target | No tests | One | Two | Three | Four | Five |
|---|---:|---:|---:|---:|---:|---:|
| $5,5$ and $5,5$ | 285 | 59 | 19 | 6 | 2 | 1 |
| $5,5$ and $6,5$ | 330 | 30 | 5 | 1 | 1 | 1 |

The divisor is a gcd of integer polynomials. For each prime, only
the first digit of the pair count affects divisibility. Above
$2m$ all divisors are units. For each remaining prime the checker
records the set of rivals excluded by each remainder that keeps
the target. A remainder matching no offset can exclude nobody.
Every combination using distinct primes is attainable by the
Chinese remainder theorem.

The search orders these sets by decreasing size. With $h$ tests
left and next set size $L$, no continuation can remove more than
$hL$ current survivors. The search skips a branch only when
this cannot improve the best known count at any remaining depth,
or when a test is redundant or repeats a prime. The final step
to one survivor is certified by the displayed examples.

Among all leading partitions the same tests keep 589 and 2,979
respectively. The full comparison at the specified widths gives

| Budget | Leading partitions | Winning divisor | Next within the family | Next overall |
|---|---:|---:|---:|---:|
| 230 | 24,842 | 15,360 | 15,641,600 | 18,048 |
| 252 | 35,002 | 16,384 | 1,146,880 | 192,512 |

[PairedExample.lean](lean/PairedExample.lean) checks the 330 splits
at 252, their three successive tests and the two smallest divisors
in that family. The minima over all widths and the full leading
comparisons are Python calculations.

### A win can be invisible to every such test

At the [survey width](paired-widths.txt) for the all-equal split
at 230, the target again wins with $15{,}360=2^{10}\cdot3\cdot5$.
Six splits have divisors supported entirely on 2, 3 and 5. For
instance, changing the repeats to $8,2$ gives 1,474,560. Any
prime absent from the winner is absent from all six. At that
particular width no number of absence tests can isolate the
winner. The choice of width in the first table matters.

## 3. Can four large costs win together?

**Claim.** Fix $0<\delta\le1/4$. For all sufficiently large $k$,
take any split as in section 1 with $\min(a,e)\ge\delta k$.
There is an infinite progression of pair counts on which $X$
has strictly smallest divisor among **all** leading candidates.
Consequently it gives the unique longest wait for all sufficiently
large counts on that progression.

Both equalities $a=b$ and $d=e$ are permitted, together or
separately. This includes every surplus $r\le k$ for which the
costs fit. One specified prime $p\ge(\log k)^2$ may be left free,
so the target's local period at $p$ divides the least period of
the minimum by the [free-prime argument](DISPLACED.md#5-why-this-forces-period-factors).

This is a written argument awaiting independent review. It gives
no numerical starting height. The comparison does not follow
from geometric identification alone. We will use three families
of reflected square indices for long stretches, then handle two
independent changes of boundary for nearly identical rivals.

### Counting the centres of a rival

Use the [canonical centres](DISPLACED.md#1-the-centre-remembers-the-shift).
Keep all five listed centres even if a target stretch is empty.
Write $A',B',M',C',D'$ for the counts in a rival $Y$, excluding
position $k$. Let $z$ count all unlisted positions.

Before the first active repeat, the defect from $K$ is twice
the total of the raises that have ended plus the number still
active. Once a repeat is active the centre is at least $(k+1)^2$.
In particular the [end bound for the second stretch](DOUBLE.md#2-why-the-second-stretch-cannot-run-late-for-free)
still applies. If $B$ reaches position $b$, the next drop
of a raise skips $M$ and leaves at least $a$ unlisted positions
before the first possible repeat. Thus when $z<a$ and $B'>0$,
we have $A'+B'\le b$. An $A$ stretch always starts at zero or one.

For the other end, list the repeats of $Y$ from largest to
smallest, writing $w,l$ for the first two sizes, padding missing
entries with zero. With $j\ge1$ active repeats the centre is
$(k+j)^2$ plus twice the inactive repeat total. It lies below
$(k+j+1)^2$. This gives two useful facts.

* $D$ requires exactly two repeats, both active, so $D'=l$
  for a two-entry list and zero otherwise.
* $C$ requires one active repeat with the remaining sizes summing
  to $e$. When present, its stretch is $[k-w,k-l)$, with $l\le e$.
  Its square indices run from $k-w+1$ to $k-l$.

In particular $C'+D'\le w$. If $A,M,D$ are all present, the
upper-centre result of section 1 forces two raises $[u,v]$
with $u\le v$ and $u+v=a+b$. The repeats are $[w,l]$ with
$w+l=d+e$. We will exploit both fixed totals.

### A comparison that allows either pair to change

Set $\varepsilon=\delta/16$. Give $A,B,M,C,D$ prices
$0,\kappa,5\kappa,3\kappa,2\kappa$ per position. Here
$\kappa>0$ is small and fixed after the prime intervals below
are chosen. An unlisted position costs $S/6$, where
$S\sim0.04\log k$. Subtracting the target's total gives

$$
\kappa F+(S/6-5\kappa)z,\qquad
F=(a-A')+4(b-A'-B')+2(d-C'-D')+(e-D').
$$

1. When $z\ge\delta k/8$, the gain is of order $k\log k$ since
   $F\ge-8k$.
2. If $A'>a+\varepsilon k$, $C'+D'>d+\varepsilon k$ or
   $D'>e+\varepsilon k$, the reflected indices below give
   an extra gain of at least $C_\delta k$. Choose
   $8\kappa<C_\delta/2$.
3. Otherwise with $z<\delta k/8$, the bound on $B$ or the
   bound on $A'$ gives $A'+B'\le b+\varepsilon k$.
   Hence $M'\ge a+e+c-2\varepsilon k-z>0$. If either $A'$
   or $D'$ vanishes we have $F\ge(\delta-7\varepsilon)k$.
4. All remaining rivals have $A,M,D$ and the two fixed totals
   above. We can compare the changes to the two pairs separately.

In case 4 let $\Delta=u-a$ and $\Gamma=l-e$. Put $z_L=v-u$
when $\Delta\ne0$ and zero otherwise. Put $z_R=w-l$ when
$\Gamma\ne0$ and zero otherwise. The second centre is unlisted
when the raises change, and the fourth when the repeats change.
Therefore $z=z_L+z_R$ and

$$
F=3\Delta+4z_L+\Gamma+2z_R
\ \ge\ N_L+N_R=N,\qquad
N_L=|\Delta|+z_L,\quad N_R=|\Gamma|+z_R.
$$

For a negative change use $z_L\ge2|\Delta|$ or
$z_R\ge2|\Gamma|$ on that side. Since this is a different
partition, $N>0$. On the left any changes lie in
$[\min(a,u),\max(b,v))$, and on the right in
$[\min(t,k-w),\max(s,k-l))$. Ignore a side that did not change.
These intervals are disjoint, of lengths at most $2N_L,2N_R$
respectively. Their union is contained in

$$
[a-N_L,a+2N_L]\ \cup\ [s-2N_R,s+N_R].
$$

This lets us compare costs on short intervals even when both
boundaries move and the unchanged middle is very long.

## 4. From centre counts to divisor gains

Write the gain as $\log(d_Y(n)/d_X(n))$ for divisors $d_Y,d_X$.
All constants below are uniform for fixed $\delta$. Exclude the
optional prime $p$ from all choices and sums. We use the
[omission and concentration argument](DOUBLE.md#3-turning-the-prices-into-actual-divisors)
with five centres. Here are the details of the adaptation.

For $q\le2m$ cap valuations at $2\lfloor\log_q(2m)\rfloor$.
Count each valuation times $\log q$ before omission. The divisor
then saves at most two adjacent costs, or $O(\log k)$ per prime.
A single hit with a neighbouring gap of one can be omitted freely.
Two nonadjacent hits always cost at least $\log q$.

Fix the digits through $Z=(\log k)^{10}$, for instance all zero.
For each listed centre $R$ let $\alpha_R$ be its sum of small
prime root densities, weighted by $\log q$ at each capped level,
as in the [small-prime calculation](DOUBLE.md#small-primes-and-biased-first-digits).
It is $O(\log\log k)$, with total boundary error $O(\log^{11}k)$
on each arc of consecutive square indices.

For $k^{0.04}<q\le k^{0.08}$ put
$S=\sum(\log q)/q=0.04\log k+O(1)$ and set

$$
\lambda_R=\frac16+\frac{\alpha_R-\mathrm{price}(R)}S.
$$

Choose independent first digits of $n$ in this band with
probabilities $q^{-1}(1-\sum_R\lambda_R\chi_q(R-n))$, using
the quadratic character. The five weights are positive with
sum tending to $5/6$. For any possible centre $E$ the cost
per position on complete blocks at the first level is

$$
W_E=\sum_{\text{band}}(1+\chi_q(E-n))\frac{\log q}{q}.
$$

The character cross sum is $q-1$ for coincident centres modulo
$q$ and $-1$ otherwise. Primes dividing a nonzero centre
difference carry weight $O(k^{-0.04}\log k)$. Hence the mean is
$S-\lambda_E S+o(1)$ with $\lambda_E=0$ for unlisted centres.
The variance is $O(k^{-0.04}\log^2 k)$ and each centred summand
is $O(k^{-0.04}\log k)$. The [independent sum bound](RANGE.md#2-the-initial-cost)
gives a choice with errors $o(1)$ simultaneously for the
$O(k^2)$ possible centres. Partial blocks cost $O(k^{0.08}\log k)$
per arc.

Choose the second digit to keep all five $R-n$ nonzero modulo
$q^2$. This forbids at most five digits. The target has at most
two roots per higher level on each arc, so the added cost on
length $h$ is $O(h k^{-0.04}\log k+k^{0.08}\log k)$. Ignore
higher levels for rivals. The small-prime costs cancel the
corrections in $\lambda_R$. The result is a common baseline
$5S/6$ plus the prices of section 3, as a lower bound at
unlisted centres.

Each list uses $O(\sqrt k)$ arcs, since the sum of $j$ distinct
positive costs is at least $j(j+1)/2$. The free prime costs at
most $O(h\log p/p+\log k)$ per target arc when $p\le 2m$ by
the [arc estimate](RANGE.md#2-the-initial-cost). Thus the error
including all omissions here is $o(k)$. In case 4 cancel common
raw costs outside the changed intervals, keeping the full
omission allowance. There are only boundedly many changed arcs,
with total length at most $2N$. The error then is

$$
o(N)+O(k^{0.08}\log k+\log^{11} k).
$$

This is $o(N)$ for $N>k^{0.15}$.

### Three comparisons by reflection

For each of the following intervals use all its primes after
reserving those of section 5, omitting $p$ and the prime divisors
of differences between the five centres. In each interval we
choose a square index $j$ and set $n=R-j^2$ locally. Require
$j^2+E-R$ to be a nonsquare for every other listed centre $E$,
so only the rule for $R$ can hit in the target.

The [interval count](DOUBLE.md#4-detecting-an-overlong-outer-stretch)
applies with four distinct nonzero differences. In any interval
$I$ of length at most $q$ the count of usable indices is
$|I|/16+O(q^{3/4})$. In the same proof each nonempty product
of quadratics is squarefree of degree at most eight. There are
at most 64 shift differences for which two translates share a root.
All other terms use the [Weil bound, Proposition 2.2](https://mathweb.ucsd.edu/~trshin/papers/polynomial_progressions_two_three.pdf#page=5).
Averaging over $\lfloor\sqrt q\rfloor$ shifts and applying
Cauchy–Schwarz gives the stated error. All our intervals for
$j$ have length of order $k$ and $q$ is of order $k$.
At any unused prime above $Z$ take all five differences $R-n$
nonsquare. After merging coincident centres the same complete
bound for products of linear factors gives at least
$q/32-O(\sqrt q)$ choices, so these primes cannot hurt us.

Put $H=\varepsilon k$. For an excessive $A'$ use
$5a/4\le q\le7a/4$ and $j\in[a,a+H/2]$, with $R=A$.
Only $q-j$ occurs on the target's upper stretch, well inside it.
A rival with $A'>a+H$ includes both $j$ and $q-j$, even if
its upper stretch begins at one. They are nonadjacent.

For the two other intervals use this table.

| Excess | Centre $R$ | $L$ | $U$ |
|---|---|---|---|
| $C'+D'>d+H$ and $D'\le e+H$ | $C$ | $t$ | $s$ |
| $D'>e+H$ | $D$ | $s$ | $k$ |

Take primes and indices in the intervals

$$
q=L+U-\xi,\quad H/3\le\xi\le2H/5,\qquad
j=L-\beta,\quad H/4\le\beta\le3H/10.
$$

Then $q>k+2$ for large $k$ since $t+s=k+a+b+c$.
The reflected index satisfies

$$
U-3H/20\le q-j\le U-H/30,\qquad (q-j)-j\ge H/10.
$$

The chosen $j$ precedes the target's stretch, so the target has
at most one hit. All neighbouring gaps there are one. For $C$,
the excess implies $C'>0$ and $w>d+H$. Its square indices
in the rival start at $k-w+1<t-H+1$ and end at $k-l\ge s$.
For $D$ the rival starts at $k-D'+2<s-H+2$ and ends at $k+2$.
Both indices therefore occur in each relevant rival, even when
$t=s$ and the target has no $C$ stretch.

The intervals for the right side are disjoint, their reference
sums differing by $d\ge\delta k$. Both lie above the first
interval since $a<k/2$. Each has length at least a fixed
positive multiple of $k$. By the prime number theorem each
contains $\gg_\delta k/\log k$ primes uniformly in the split.
Excluding $O(k^{0.30})$ reserved primes and $O_\delta(1)$ others
preserves that bound. Each excessive rival thus pays at least
$C_\delta k$ in log gain for some fixed $C_\delta>0$, and none
of these primes harms the target against any rival.

## 5. Closing both gaps at once

It remains to handle case 4 for $N\le k^{0.15}$. The key is that
a new offset on one side depends only on the change to that side.
We need one assignment for each changed $u$ or $l$, even when
both pairs change together.

For the left side use the [two offsets from the previous proof](DOUBLE.md#5-when-the-raises-almost-coincide).
For $u>a$ the rival has $y=A-a^2$ at $a$, strictly between
$x_{a-1}$ and $x_a$. For $u<a$ it has $y=A-(u+1)^2+2$ at $u$,
strictly between $x_u$ and $x_{u+1}$.

For the right side the two shifts make the changes particularly small.

* When $l>e$ we have $d-e\ge2$. At $s-1$ the rival is already
  on its last stretch. Its new value is $y=x_{s-1}+2$, strictly
  between $x_{s-1}$ and $x_{s-2}$.
* When $l<e$, set $i=k-l-1$. The rival is still on its
  penultimate stretch while the target has reached the last one.
  The new value is $y=x_i-2$, strictly between $x_i$ and $x_{i+1}$.

All four inequalities follow by substituting the square rules.
No chosen $y$ occurs in the target.

### Assigning primes

Exclude from consideration as shared positions the indices within
$5\sqrt k$ of any of $a,b,t,s$. Every rival of case 4 with
$N\le\sqrt k$ agrees with the target elsewhere, including at
neighbours of those shared positions. Their gaps are one.

For each $y$ take the first $\lfloor\delta k/2\rfloor$ positions,
a shared arc of length $h$ on $A$. The [prime supply argument](CENTRES.md#supply)
applies to $\prod_{i<h}|y-x_i|$. Every distance is of order
$k^2$ since the changed index lies near $a$ or $s$, both at
least $\delta k$ from zero, and the first arc ends by $\delta k/2$.
Thus the log product is at least $2h\log k-O_\delta(k)$.
Counting square roots at each power bounds the log weight from
primes through $\eta k$ by $2h\log(\eta k)+O_\delta(k)$ uniformly
for small fixed $\eta$. Choose $\eta$ small enough to leave at
least $k$ of log weight. Each larger prime contributes only
$O_\eta(\log k)$.

There are therefore $\gg_\delta k/\log k$ large primes for each
$y$. Discard $p$ and every prime hitting a position we set aside
when $n=y$. There are $O_\eta(\sqrt k)$ such exclusions since
each difference is nonzero and $O(k^2)$. There are $O(k^{0.15})$
choices of changed $u$ or $l$ under consideration. Before selecting
the reflected primes assign $\lceil k^{0.15}\rceil$ distinct
primes to each, without reuse. Set $n=y$ modulo the respective
capped powers.

All target hits at an assigned prime are shared, with at least one.
A rival with $N\le\sqrt k$ cannot save more of these hits than
the target can. A rival containing $y$ must omit that factor
in every nonzero omission product at the formal width $y$.
The factor is far from all shared hits, so they all remain.
The target can omit at least one. This earns at least $\log q$
per assigned prime against the intended rival and loses nothing
against the other close rivals. Against arbitrary rivals the
entire possible loss is $O_\delta(k^{0.30}\log k)=o(\sqrt k)$
since every assigned prime is above $\eta k$.

### Putting the choices together

Cases 1 to 3 have a positive margin of order at least $k$ after
the reflected primes and before the $o(k)$ errors. In case 4
when $N>\sqrt k$, the margin $\kappa N$ absorbs the local error
and the entire possible loss at assigned primes. When
$k^{0.15}<N\le\sqrt k$ the error is still $o(N)$ and the
assigned primes cause no loss. Finally if $N\le k^{0.15}$,
at least one side changed, gaining $\gg k^{0.15}\log k$ at
its assigned primes. This dominates the remaining local error.

The Chinese remainder theorem combines all chosen residues.
The comparisons hold for every digit choice at the free prime.
Fixing it too gives constant divisors on a progression. The
strictly smallest divisor gives the largest leading coefficient,
so $X$ wins uniquely for all sufficiently large widths on that
progression. This proves the claim.

## 6. Finite checks and replay

We tested every split into two positive raises and two positive
repeats at the ends of six rows, including small costs, equal
pairs and cases where both pairs are equal. Each target has its
own width. **All 2,186 targets won strictly** against every other
leading partition at their budget.

| Height | Twos | Splits | Leading candidates |
|---:|---:|---:|---:|
| 19 | 209 | 240 | 17,490 |
| 20 | 230 | 285 | 24,842 |
| 21 | 252 | 330 | 35,002 |
| 22 | 275 | 385 | 49,010 |
| 23 | 299 | 440 | 68,150 |
| 24 | 324 | 506 | 94,235 |

Each line of [paired-widths.txt](paired-widths.txt) gives
$k,a,b,d,e,n$. A search using local valuations found these widths.
The [integer replay](paired_checks.py) uses the
[prefix gcd bound](DOUBLE.md#7-what-we-checked) and exact divisor
calculations for 119,363,804 rival comparisons. It also checks the
[actual-win bounds](ALL-WINNERS.md#reading-the-evidence), so these
targets win at the recorded widths and after adding any
nonnegative multiple of the combined divisor period.

A separate check through height 13 covers all surpluses with a
paired candidate. It checks 454,430 rival comparisons including
the five samples, centre counts, price inequalities, intervals
of change and new offsets. These finite checks provide no
starting height for section 3.

~~~sh
python3 paired_example.py
python3 paired_checks.py --jobs 6
python3 paired_figure.py
cd lean
lake build
lake env leanchecker --fresh Paired
lake env leanchecker --fresh PairedOffsets
lake env leanchecker --fresh PairedSharp
lake env leanchecker --fresh PairedExample
~~~

A next question is how the least number of readings changes when
one or both pairs are equal or adjacent. The disjoint intervals
in the lower bound can then disappear. Can one predict the exact
number directly from the four sizes?
