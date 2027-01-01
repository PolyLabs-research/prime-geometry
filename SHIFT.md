# Can we read the first group using only smaller rows?

How much of the prime table do we need to test the
[staircase error bound](STAIRCASE-RH.md)? Each group compares the
sum of prime logarithms in several intervals with the number of
integer rows they cover. The first group reaches the largest primes.

At $m=131{,}072$ the first retained group asks about primes in rows
47,721,859 through 95,443,717. The next three groups continue down
to row 5,965,233. **We can replace all four readings using only
rows up to 5,965,232.** The one retained late group already fits there.

![Original groups occupy consecutive intervals. All four replacements fit below the lowest of those intervals.](figures/shift-window.svg)

There is a price for moving a reading. At each height we add up
the absolute errors of all the moves, even if some cancel.
[Lean proves](analytic/ShiftLimit.lean) that this total divided by
$m(\log m)^2$ tends to zero. That is the scale of the
[unpaired bound](COMBINED.md) we are trying to prove.

The open problem is to bound the **replacement readings themselves**
together with the groups we left alone. They can still be large.
The result gives us a smaller region in which to look for cancellation.

## What changes in the test?

Let $N=m^2$, $L=1+\lfloor\log m\rfloor$ and $K=5L-1$ for an
integer $m\ge2$. Logs are natural. At each integer row $j$, record

$$
E(j)=\theta(j)-j,\qquad \theta(j)=\sum_{p\le j,\ p\text{ prime}}\log p.
$$

A group starts at $Q=15L\cdot 2^i$ for $i\ge0$ and is complete
when $2Q\le m$. We use the [previous cutoff](COMBINED.md#the-part-we-can-bound)
to keep just the complete groups with $QK^2<mW(K)$, where
$W(K)=\sum_{r=1}^K |a_r|$ is the total absolute removal weight.

The key is to **freeze the weights**. Use the original $m$ to choose
the group and the weights $w_q$ once. Vary only the height $n$ in

$$
B_Q(n)=\sum_{q=Q}^{2Q-1} w_q
\left(E(\lfloor n/q\rfloor)-E(\lfloor n/(q+1)\rfloor)\right).
$$

The early groups ($Q^2<Km$) originally read $B_Q(N)$. Put

$$
P=\min\{K^3,\lfloor\sqrt{Km}\rfloor\},\qquad R=\lfloor P/Q\rfloor.
$$

* If $Q<P$, the group is early. Replace its reading by $H_Q$ below.
  In the unpaired test, charge $|H_Q|$ once for this whole group.
* If $Q\ge P$, leave the group alone. This includes every late
  group, where the [sign stretches](STRETCHES.md) still count separately
  in the unpaired test.

For the [overlap coefficients](INTERVAL-OVERLAP.md), write

$$
 b_s(d)=\sum_{\substack{r\mid d\\r\le s}} a_r(-1)^{d/r-1}.
$$

The $a_r$ are defined successively so $b_s(1)=1$ and
$b_s(d)=0$ whenever $2\le d\le s$.
The [replacement](analytic/ShiftDefs.lean) is

$$
\boxed{H_Q=-\sum_{d=R+1}^{N} b_R(d) B_Q(\lfloor N/d\rfloor).}
$$

For instance, when $R=1$ it starts with the half-height reading,
subtracts the third-height reading, adds the quarter-height reading
and continues alternating. A larger $R$ removes all the intervening
copies through $R$ and adjusts the weights of the rest.

## How far down do the readings move?

The largest possible endpoint in the new sum is

$$
\left\lfloor\frac{N}{Q(R+1)}\right\rfloor
\le \left\lfloor\frac{N}{P+1}\right\rfloor.
$$

Indeed $Q(R+1)>P$. Also $R\ge1$, so the new rows end at or below
$\lfloor N/(2Q)\rfloor$. The original group begins **one row above**
that endpoint. Two sums can share a boundary value of $E$ while
using disjoint increments $E(j)-E(j-1)$.

For the groups starting at $Q\ge P$, even the neighbouring densities
use only endpoints at or below $\lfloor N/P\rfloor$.
[The full test in Lean](analytic/ShiftWindow.lean) accepts any table
agreeing with $E$ up to that limit, including at zero. Change everything
above it and both relocated totals stay exactly the same.

At $m=131{,}072$, we have $K=59$ and $P=2{,}780$. The four products
$180\cdot16$, $360\cdot8$, $720\cdot4$ and $1{,}440\cdot2$ all equal
2,880. This is also the start of the remaining late group. The exact
upper endpoint here is therefore a little lower than the general
bound of 6,179,809.

For all sufficiently large $m$, we have $m\ge K^5$ and hence $P=K^3$.
[Lean proves](analytic/ShiftLimit.lean) the integer comparison

$$
4 L^2\left\lfloor\frac{m^2}{P}\right\rfloor
\le \left\lfloor\frac{m^2}{15L}\right\rfloor
\qquad\text{eventually}.
$$

The maximum row index drops by at least a factor of $4L^2$ in this
regime. This compares upper endpoints. The new sums can revisit a row
many times, and they can use rows below the old lower cutoff $m$.

## Why the total price is small

### 1. Write the error exactly

For any sequence $F$, let
$\mathcal A F(n)=\sum_{s=1}^n(-1)^{s-1}F(\lfloor n/s\rfloor)$.
Expand the right side of

$$
B_Q(N)-H_Q
=\sum_{r=1}^{R}a_r\,\mathcal A B_Q(\lfloor N/r\rfloor).
$$

Grouping by $d=rs$ gives coefficient $b_R(d)$.
Only $d=1$ survives through $R$. All the later terms make up $-H_Q$.
The identity is [exact in Lean](analytic/ShiftIdentity.lean)
because successive integer divisions by $r$ and $s$ give division
by $rs$ with no extra rounding.

Since we fixed the weights, the same floor identity lets us pass
$\mathcal A$ through the band sum and apply it directly to $E$.
The [earlier alternating estimate](analytic/FirstAltTheta.lean)
gives an unconditional constant $C$ with
$|\mathcal A E(j)|\le C\sqrt j$. The estimate uses the alternating
prime-power sum, the corresponding integer sum and the total weight
of higher prime powers.

### 2. Count endpoints before taking absolute values

The weight formula on $Q\le q<2Q$ is

$$
w_q=\sum_{d=1}^{2Q} b_K(d)
\left(2\,\mathbf 1_{4d\le q<5d}-\mathbf 1_{3d\le q<4d}\right).
$$

Intersect each of the two intervals with $[Q,2Q)$. The differences
over any nonempty intersection telescope to just two endpoints.
If each endpoint is bounded in magnitude by $M$, the two pieces
cost at most $4M$ and $2M$ before multiplying by $|b_K(d)|$.
This [telescoping step](analytic/ShiftWidth.lean) keeps the
cancellation lost in the [rowwise approach](COMBINED.md#why-the-same-argument-cannot-cover-everything).

Define $J(s)=\sum_{r=1}^s |a_r|/r$. Then

$$
\sum_{d\le u}|b_K(d)|\le u J(K),\qquad
\sum_{r\le R}\frac{|a_r|}{\sqrt r}\le\sqrt R J(R),
\qquad J(s)\le 3(1+\log s)^2\quad(s\ge1).
$$

For the first inequality [count multiples of each $r$](analytic/ShiftMass.lean).
For the second use $\sqrt r\le\sqrt R$. For the third use the
[doubling recurrence](analytic/CombinedWeight.lean) for $a_r$.
The factor two at even indices cancels against the denominator in
$J$, leaving [one harmonic sum per halving](analytic/ShiftCost.lean).

At height $\lfloor N/r\rfloor$ take $M=Cm/\sqrt{Qr}$.
The two endpoints per piece give
$|\mathcal A B_Q(\lfloor N/r\rfloor)|\le12Cm\sqrt{Q/r}\,J(K)$.
Thus the [price at any positive depth](analytic/ShiftAlt.lean) satisfies

$$
|B_Q(N)-H_Q|\le12Cm\sqrt{QR}\,J(K)J(R).
$$

### 3. Add the prices without pairing

Our choice of $R$ ensures $QR\le P\le K^3$.
The [price per group](analytic/ShiftBound.lean) is at most
$972CmK^{3/2}(1+\log K)^4$. The starts double, so at most
$6(1+\log K)$ of them can be below $P$. Even summing over
**all** complete groups below $P$, including any omitted by the
previous cutoff, [Lean gives](analytic/ShiftCore.lean)

$$
\Delta(m)=\sum_{\substack{Q<P\\2Q\le m}} |B_Q(N)-H_Q|
\le5832CmK^{3/2}(1+\log K)^5.
$$

One more logarithmic factor [still fits](analytic/ShiftScale.lean)
since $(1+\log K)^6\le 12^6 e^{-11/2}\sqrt K$.
Using $K\le15\log m$ yields a fixed $D$ with

$$
0\le\frac{\Delta(m)}{m(\log m)^2}
\le\frac{D}{1+\log K}\longrightarrow0.
$$

### 4. Transfer the two tests

For a single group, the change in its absolute cost is at most
$|B_Q(N)-H_Q|$ by the reverse triangle inequality. Thus each total
changes by at most $\Delta(m)$, whether or not we keep the signs.
The [resulting Lean theorems](analytic/ShiftCriterion.lean) say

| Test on the retained groups after moving | What a uniform $O(m\log^2m)$ estimate means |
|---|---|
| Sum the absolute costs of early groups and individual late stretches | Equivalent to the **full unpaired bound**. It would imply RH. |
| Sum everything with signs, then take one absolute value | Equivalent to **RH**. |

No converse from RH to the unpaired bound has been established here.

## What the examples show

The [checked examples](shift-examples.csv) cover 19 retained early
groups at six selected heights. Each entry below bounds the sum of
the absolute replacement errors for those groups at that height,
divided by $m(\log m)^2$.

| $m$ | Largest original row | Largest nonzero shifted endpoint | Error ratio below |
|---:|---:|---:|---:|
| 2,766 | 63,756 | 21,252 | 0.010556 |
| 9,497 | 601,286 | 117,899 | 0.009986 |
| 65,536 | 23,860,929 | 2,169,175 | 0.008406 |
| 99,509 | 55,011,339 | 3,929,381 | 0.003833 |
| 103,354 | 59,344,718 | 4,238,908 | 0.002435 |
| 131,072 | 95,443,717 | 5,965,232 | 0.006641 |

At $m=9{,}497$, the group at $Q=150$ changes from about
$-58{,}340$ to $-66{,}284$. The group at $Q=300$ changes from
about $70{,}244$ to $70{,}255$. At $m=65{,}536$, the first group
even changes sign, from about $-13{,}201$ to $+13{,}413$.
The asymptotic theorem controls the total price relative to the
target scale. It gives no relative guarantee for an individual group.

## Can we combine copies of the same row first?

How much cancellation happens **within one shifted group** when
different copies use the same rows? A direct way to ask this is to
give each row one combined coefficient before estimating anything.

For row $j$ put $t=\lfloor N/j\rfloor$. In the copy at denominator $d$
its band is exactly $\lfloor t/d\rfloor$. [Lean gives](analytic/ShiftRows.lean)
the following expansion of $H_Q$.

$$
c_Q(t)=-\sum_{\substack{R<d\le t\\Q\le\lfloor t/d\rfloor<2Q}}
 b_R(d)\,w_{\lfloor t/d\rfloor},\qquad
H_Q=\sum_{j=1}^{N}c_Q(\lfloor N/j\rfloor)(E(j)-E(j-1)).
$$

There is a useful warning in the [first numerical check](shift_checks.py).
At $m=2{,}766$, $Q=120$ and $R=2$, summing the absolute coefficients
of all the copies separately gives 6,555,668. Combining copies of
each row first drops that sum to **911,750**. Exactly 47 of 21,252
rows cancel completely.

Yet rows $j\ge8$ alone still carry absolute weight 911,581.
Every such row has $|E(j)-E(j-1)|\ge1$, since a prime there
has logarithm greater than two. So even after the overlaps, charging
each row separately costs more than $5m(\log m)^2$ at this height.
The signed replacement is only about 4,014.

![At quotient 360 a single copy contributes 59 rows. The four prime rows partially cancel 55 contributions of minus four.](figures/shift-first-band.svg)

At quotient 360 each row has combined weight $+4$. The 55 composite
rows contribute $-220$ in total. The four primes contribute about
$+143.41$. Keeping the signs gives $-76.59$ in this band. Charging
each row separately gives about $363.41$.

### Can a larger constant rescue the rowwise estimate?

**No.** For every $C\ge0$ there are arbitrarily large $m$ whose first
group is complete, retained and moved, with

$$
\sum_{j=1}^{N} |c_Q(\lfloor N/j\rfloor)(E(j)-E(j-1))|
> C m(\log m)^2,\qquad Q=15L.
$$

This is a [second obstruction in Lean](analytic/ShiftBarrier.lean).
It applies **after all copies of each row have been combined**.

1. Let $d_0>R$ be the first index with $b_R(d_0)\ne0$.
   [It exists by $2R$](analytic/ShiftFirst.lean). For $R<d\le2R$,
   every proper divisor is at most $R$, so $b_R(d)=-a_d$. There
   is a power of two $2^{v+1}$ in this interval and its removal
   coefficient is $2^v$. The coefficients are integers, so
   $|b_R(d_0)|\ge1$.
2. At $t_0=Qd_0$ only that copy contributes. All earlier coefficients
   above $R$ vanish. For any later $d$, $\lfloor t_0/d\rfloor<Q$.
   Hence $c_Q(t_0)=-b_R(d_0)w_Q$. At the [binary levels](analytic/CombinedFirst.lean)
   $L=2^{u+1}$ we have $w_Q=-2^u$, so $|c_Q(t_0)|\ge1$.
3. We have $t_0\le2QR\le2K^3\le250L^3$. For large enough $m$ we
   have $2t_0\le m$ and the [band length bound](analytic/CombinedRows.lean)
   gives at least $m^2/(4t_0^2)$ rows at quotient $t_0$. They are
   above $m\ge8$, so each costs at least one when charged separately.
   The whole rowwise cost divided by $m(\log m)^2$ is at least
   $m/(250{,}000L^8)$.
4. [Binary levels occur](analytic/ShiftLevel.lean) with $m/L^8$
   arbitrarily large. The first group is complete, retained and
   moved at these heights. This gives the claimed violations.

## What remains open?

Taking a single absolute value **after summing the group** still allows
its distinct rows to cancel. The obstruction leaves that route open.
One concrete place to start is the part where only $d_0$ contributes.
It covers $Qd_0\le t<\min(2Qd_0,Qd_1)$,
where $d_1$ is the index of the next nonzero copy. There the sum reduces to one
weighted sequence of consecutive prime intervals. Can its signed
error be bounded directly, or must it cancel against a later part
of the same group?

A proof of the unpaired estimate must control the sum of the absolute
group readings, including the unchanged early groups and the remaining
late stretches. That estimate remains open.

## Reproduce

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv shift_scan.cpp -o /tmp/shift-scan
/tmp/shift-scan > /tmp/shift.csv
python3 shift_checks.py /tmp/shift.csv
python3 shift_figure.py
~~~

The [scanner](shift_scan.cpp) checks the identity coefficient by
coefficient before evaluating prime logarithms. The [Python check](shift_checks.py)
reconstructs the cutoffs, checks the intervals and evaluates the
smallest example directly. Add the flag <code>--neighbours /tmp/neighbours.csv</code>
to compare the original readings with the [earlier scan](STRETCHES.md#reproduce-and-verify).
The CSV stores signed values and ratios in billionths. Use
<code>--write</code> to regenerate it. The [Lean audit](analytic/README.md)
is independent of the numerical examples.
