# Can a different partition keep winning forever?

With six twos, the same partition wins at every width from 73 pairs
onward. Give the walk one more two and that stops happening.

With **seven twos**, the winner at 44 pairs is $4+2+1$. At 1,144 pairs
it wins again. In fact, advancing by 1,100 pairs preserves every winner
from 21 onward. Yet the formula that gives the longest wait at 44 pairs
divides a cubic by eight. At 1,144 it divides the same cubic by sixteen.

![The same nineteen winning partitions appear twice, 1,100 widths apart. At the centre the blue square changes from 8 to 16. The entire rule repeats after 2,200 widths.](figures/quasi.svg)

A **turn** visits $n$ disjoint pairs in a fixed order. A high choice
falls and releases a two. A low choice rises if there is a two to
spend. Otherwise the visit is blocked. A budget of $b$ twos allows any
start with at most $b$ high choices. How many complete turns does the slowest start need to return for the
first time? Call this
maximum $T_b(n)$.

[How the walk works](README.md) · [Where the partitions come from](ELIMINATION.md)
· [Why six gives cubic growth](GROWTH.md) · [Lean guide](lean/README.md)

## The rule for every budget

**Theorem.** For each fixed budget $b$, there are a positive integer
$M$, a threshold $N$ and rational polynomials $P_0,\ldots,P_{M-1}$ such that

$$
T_b(n)=P_{n\bmod M}(n)\quad\text{for every }n\ge N.
$$

This is called an **eventual quasi-polynomial**. The choice of polynomial
repeats. The number of turns can keep growing. For example, knowing
which formula applies at 44 pairs tells us which one to use at 2,244,
where we evaluate it at the new width.

There is a stronger statement. In each remainder class, the **entire
set of winning partitions** is eventually constant, including ties.
The previous [growth theorem](GROWTH.md) implies that each polynomial
has degree equal to the largest $k$ with $1+2+\cdots+k\le b$. Indeed a
smaller or larger degree would violate one of its two bounds along that
infinite progression.

Lean proves [eventual quasi-polynomiality and stable winners](lean/Quasi.lean)
for the original binary turn rule, including budget zero. It uses
$x=n-(2b+1)$ so that all polynomial numerators have natural coefficients.
The shift just renames the remainder classes, and substituting for $x$
gives the statement above.

## Why the pattern must repeat

Fix a partition. Put all extra marks at one gap in each deletion layer.
By [the full-spacing theorem](lean/GrowthFull.lean), its period is a
multiple of every attainable period for that partition. So we need
only one candidate per partition.

**First, keep the products intact.** When two cycles must line up, use
the product of their lengths before removing the common factor. In the
[raw recurrence](lean/GrowthRaw.lean), every reduced width is the original
width minus a constant. The raw visit length and descent count come from
additions and multiplications. Both are [polynomials](lean/QuasiCurves.lean)
in the shifted width. Each new distinct row length introduces one factor
linear in $n$.

**Next, keep track of the divisions.** Suppose the raw length is $F$
and the product of divisions so far is $d$. At an active layer of
width $h$, the true length is $F/d$, so the next cumulative divisor is

$$
d' = d\gcd(h,F/d)=\gcd(dh,F).
$$

The conversion from visits to turns does the same thing with $h=n$.
A layer without extra marks leaves $d$ unchanged. The
[block count argument](GROWTH.md#count-the-blocks) bounds each new
factor by $B=(2b+1)^b$. There are at most $b+1$ divisions. Thus all
partial divisors divide the same positive integer, for instance
$M=(B^{b+1})!$. This coarse bound is only for proving existence.

If two widths agree modulo $M$, all raw quantities agree modulo $M$.
At the next division, both gcds divide $M$. Their two arguments agree
modulo $M$, so the gcds are equal. Induction makes the final divisor
[periodic](lean/QuasiPeriod.lean). This argument avoids any need to
divide a congruence by a potentially noninvertible integer.

**Finally, compare the polynomials.** On a fixed remainder class each
partition now gives a fixed polynomial quotient with a positive constant
denominator. Cross multiplication reduces a comparison to two ordinary
polynomials. Their highest differing coefficient decides the order
eventually. If no coefficient differs, they tie throughout. There are
finitely many partitions and remainder classes. One cutoff works for
all comparisons. Lean proves the [comparison](lean/QuasiPolynomial.lean)
and the [finite choice of winners](lean/QuasiWinner.lean) separately.

## Seven twos, exactly

Only two partitions of seven can have three different row lengths.
Write $A$ for $4+2+1$ and $B$ for $3+2+1+1$. Their longest returns at
$n\ge15$ are

$$
T_A(n)=\frac{n^3-9n^2+2n+80}{a(n)},\qquad
a(n)=\gcd\big(n\gcd(n,10),\,2n+80\big),
$$

$$
T_B(n)=\frac{n^3-14n^2+31n+110}{b(n)},\qquad
b(n)=\gcd(n+1,4)\gcd(n,110).
$$

Here $b(n)$ denotes the second divisor. The budget stays at seven.

**At every width from 21 onward, choose the smaller divisor.**
The two divisors never tie. This picks the unique winning partition
even when the two numerator values are quite different.

| Pairs | $T_A$ | $T_B$ | Actual maximum | Winning rows |
| ---: | ---: | ---: | ---: | :--- |
| 20 | 113 | 313 | **391** | 5 + 1 + 1 |
| 21 | 5,414 | 1,924 | **5,414** | 4 + 2 + 1 |
| 24 | 548 | 3,307 | **3,307** | 3 + 2 + 1 + 1 |
| 35 | 1,280 | 1,346 | **1,346** | 3 + 2 + 1 + 1 |
| 44 | 8,491 | 2,707 | **8,491** | 4 + 2 + 1 |
| 1,144 | 92,838,608 | 67,223,057 | **92,838,608** | 4 + 2 + 1 |

Here is why the shortcut works.

1. The [two formulas](lean/SevenForms.lean) give divisors with periods
   200 and 220. The [residue check](lean/SevenDivisors.lean) shows that
   $a<b$ or $5b\le4a$, and $\min(a,b)\le110$.
2. At $n\ge29$ the first numerator is larger, but less than $5/4$
   times the second. The smaller divisor therefore wins. At $n\ge130$
   even the second numerator divided by 110 beats $n^2+7n$, an
   [upper bound on all thirteen other partitions](lean/SevenOthers.lean).
3. [Lean checks the smaller widths](lean/SevenCompare.lean) from 21 to
   129. At 35 and 110 the common upper bound is too loose, so it
   [compares the other thirteen candidates directly](lean/Seven.lean).
   At 20 a quadratic family still wins.

Across a full block of 2,200 widths, $A$ wins 1,158 times and $B$
wins 1,042. There are **14 distinct pairs of winner and divisor**.
Both numerators are monic and have different quadratic coefficients,
so these are 14 different polynomials.

The Lean proofs also establish minimality. A shift preserving the
winner eventually must be divisible by **1,100**. A shift preserving
both winner and divisor eventually must be divisible by **2,200**.
The second number is the least eventual quasi-polynomial period.
Indeed, any alternative period would have to give identical polynomials
on the common arithmetic progressions, since two different polynomials
cannot agree at infinitely many points.

[Exact maximum](lean/Seven.lean) · [Periods, minimality and counts](lean/SevenDivisors.lean)
· [Last exception](lean/SevenOthers.lean)

## Computing a useful period

The rest of this note gives a smaller bound and finite calculations.
These are written arguments and [Python checks](quasi_checks.py).
The general Lean proof above is independent of this faster method.

### One step per distinct row size

List the distinct row sizes in decreasing order as
$\lambda_1>\cdots>\lambda_k>\lambda_{k+1}=0$. Count repetitions in the
following sum over **all** rows $p$ of the partition.

$$
c_i=2\sum_p\min(p,\lambda_i)-\lambda_i,\qquad
h_i=n-c_i,\qquad q_i=\lambda_i-\lambda_{i+1}\quad(i\le k).
$$

The final offset $c_{k+1}$ is zero and $h_{k+1}=n$. There are $q_i$
consecutive columns of the same height $H_i$ between the two widths,
so $h_{i+1}=h_i+q_i(2H_i-1)$.

Let $F_i$ be the raw visit length just before processing $h_i$ and
$D_i=\prod_{j<i}h_j$. Start with $F_1=D_1=1$. Then

$$
F_{i+1}=h_{i+1}F_i+q_iD_i,\qquad D_{i+1}=h_iD_i.
$$

To see this, let $A$ be the previous height and $R$ the previous raw
descent count. The block identity in raw units is
$2h_iR+F_i=2AF_i+D_i$. At the active step the new descent count is
$I=h_iR+(H_i-A)F_i$, giving $2I=(2H_i-1)F_i+D_i$.
The other $q_i-1$ steps retain $I$. Together they give length
$h_iF_i+2q_iI$, as claimed. Substitution also propagates the raw
block identity to the next width.

### The largest divisor needed

Set $d_0=1$ and $d_i=\gcd(h_i d_{i-1},F_i)$, including the final
width $n$. Write $d(n)=d_{k+1}$ and $P=\prod_{j=1}^{k+1} h_j$. The return
is $F_{k+1}/d(n)$, with divisor

$$
d(n)=\gcd\left(
   \prod_{j\ne1}h_j,\quad
   q_i\prod_{j\notin\{i,i+1\}}h_j\ \ (1\le i\le k)
\right).
$$

Indeed, unrolling the gcd gives $P$ and the terms
$F_i\prod_{j>i}h_j$. The first such term divides $P$. Replace
successive terms by their differences and use the recurrence above.
This product form is valid even at a formal width $n=c_i$.

A working modulus is

$$
M_*=\operatorname{lcm}_i d(c_i).
$$

For each prime, choose an index $i$ where $h_i$ has the highest power
of that prime dividing it. For every $j\ne i$, the power dividing
$h_j$ is at most the one dividing $c_i-c_j=h_j-h_i$. Look at the
products omitting $h_i$. Each has prime exponent no larger than the
corresponding product at $c_i$. All other products vanish there. Taking
the minimum shows $d(n)$ divides $M_*$. Since the gcd is a gcd of
integer polynomials, it is periodic modulo $M_*$. Formal offsets can
be shifted by multiples of $M_*$ into the admissible range, so $M_*$
is the **least common multiple of the divisor values**. The shortest
repeat length can be smaller.

### A common period for all partitions

There is also a short universal bound. For a positive budget $b$, let
$L$ be the least common multiple of $1,\ldots,2b$. Then **$L^2$ is a
valid eventual period for the maximum**. This can be considerably
smaller than the factorial bound used for the Lean existence proof.

Fix a prime and write $s$ for its exponent in $L$. Every nonzero
difference of offsets has exponent at most $s$, since the offsets are
distinct and lie between zero and $2b$. For $n>2b$ write $v_i$ for
the exponent in $h_i$. We claim that capping each $v_i$ at $2s$
preserves the minimum exponent in the product formula for $d(n)$.

If an index $i$ exceeds the cap, every other exponent is at most
$s$. Write $S$ for their sum. The term omitting $i$ and an adjacent
index $j$ has exponent at most $S$. Indeed its gap $q$ divides
$h_i-h_j$, whose exponent equals $v_j$ because $v_i>v_j$. Any term
retaining $i$ omits at most two other factors. Its exponent is at
least $S+2s-2s=S$ even after capping. So the minimum is unchanged.

The capped exponents depend only on $n$ modulo $L^2$, including when
$s=0$. Thus every partition divisor repeats after $L^2$ widths.
The same eventual polynomial comparison now gives the claimed period.

### A closed form for triangular budgets

At budget $k(k+1)/2$ with $k\ge1$, only the staircase
$k+(k-1)+\cdots+1$ reaches degree $k$. Number its offsets from zero.
Now $c_j=k^2-j^2$ for $0\le j\le k$, and every gap is one. In this case

$$
\boxed{M_*=k(2k-2)!}
$$

To check this, at each offset retain only the products omitting its
zero factor. The first product in the gcd is redundant because the
product omitting the first two factors divides it. Thus at $c_j$ the
gcd is the product of all nonzero distances from $c_j$ divided by the
lcm of the distances to its neighbours. The adjacent distances are
consecutive odd numbers, hence coprime. Multiplying out gives

$$
d(c_0)=(k!)^2,\qquad d(c_k)=k(2k-2)!,\qquad
d(c_j)=\frac{(k-j)!(k+j)!}{2(2j-1)(2j+1)}\quad(0<j<k).
$$

The last endpoint is a multiple of the first. Their ratio is the
Catalan number $\binom{2k-2}{k-1}/k$. For an interior index put
$r=k-j$. Expanding factorials gives the integer ratio

$$
\frac{d(c_k)}{d(c_j)}
=(2k+1)\binom{2k}{r}-8k\binom{2k-2}{r-1}.
$$

Thus the **largest** divisor already supplies the common multiple.
It occurs on all sufficiently large multiples of $M_*$ because
$c_k=0$. The staircase numerator is monic, and the other partitions
eventually lose by degree. Consequently

$$
\liminf_{n\to\infty}\frac{T_{k(k+1)/2}(n)}{n^k}
=\frac{1}{k(2k-2)!}.
$$

For instance, at ten twos the largest divisor is 2,880 while the
shortest formula period is 720.

### Finite calculations

| Budget | Degree | Winning partition period | Formula period | Curves | Last exception for $n\ge2b$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 3 | 1 | 72 | 9 | 72 |
| 7 | 3 | 1,100 | 2,200 | 14 | 20 |
| 8 | 3 | 360,360 | 360,360 | 29 | 16 |
| 10 | 4 | 1 | 720 | 36 | 1,440 |
| 15 | 5 | 1 | 25,200 | 90 | 93,625 |

The [calculator](quasi.py) enumerates a complete divisor period for
each top-degree family and reduces it to its shortest repeating block.
All numerators are monic, so the smallest divisor wins eventually.
To break a tie, compare numerator coefficients from highest degree
downwards. The examples have distinct top-degree numerators.

For a rigorous stopping rule, write the proposed winner as $F/d$.
Against a rival $G/e$, the least possible $e$ is $d$ if $F$ wins the
coefficient comparison, or $d+1$ otherwise. Expand $eF-dG$ at $n=N+x$.
A positive constant and nonnegative remaining coefficients certify the
win for every $x\ge0$. The same test against the lower-degree bound
$(n+b)n^{k-2}$ from [the growth proof](GROWTH.md) applies for $k\ge2$
and $n\ge4b$. Below these cutoffs the program compares all partitions
whenever the bounds leave room for an upset. An exception means the
eventual formula gives a different value from the actual maximum.

[Can the budget predict the shortest repeat?](PERIODS.md) gives
the exact rule for triangular budgets, explains the drop at nine
twos and links to the Lean proof of the last exception at ten.

## Reproduce

Run from the repository root with Python 3.10+ and Lean 4.35.0.

~~~sh
python3 quasi.py 7 --width 44
python3 quasi.py 7 --width 1144
python3 quasi.py 10 --width 1440
python3 quasi_checks.py
python3 quasi_figure.py
cd lean
lake build
lake env leanchecker --fresh QuasiCheck
~~~

The checks compare the compressed recurrence with the earlier
calculation on 683 partitions through budget 15, check a complete
2,200-width period against all fifteen partitions of seven, and test
the triangular divisor formula through $k=20$. The explicit residue
tables can grow large. The calculator defaults to a million entries
per table and assumes distinct top-degree numerators. For one width use [growth.py](growth.py),
which requires no period table.

These claims concern the disjoint-pair walk, with no claim about
prime distribution or priority. Independent review is welcome.
