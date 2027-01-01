# Which parts of the geometry must survive?

At budget **8,777** we can replace a list using sixteen different
costs by one using four. Look at indices 29, 127 and 128. They
give the same three numbers in both lists. More importantly,
neither neighbouring step at 29 saves a factor of five. Both
lists still need $5^8$ in their divisor period.

![Sixteen occupied cells shrink to four while the offsets 16,484, 1,134 and 859 keep their positions.](figures/sparse.svg)

The [failed half-length rule](CUTOFF.md) measured the longest
unbroken square run. A different rule works by limiting the
number of changes we allow to the underlying staircase.

## Result

Write $b=k(k+1)/2+r$ with $0\le r\le k$. The [cost lists](CORE.md)
$h,v$ have total cost $r$. A raise of size $a$ adds one to the
first $a$ distinct sizes. A repeat of size $d$ adds another part
of size $d$. Count each different size once in each list, so a
unit raise and a unit repeat count as two types. Write

$$
s(h,v)=|\operatorname{supp}(h)|+|\operatorname{supp}(v)|.
$$

**Claim. For every budget, keeping all candidates with
$s(h,v)\le15$ preserves the combined divisor period $U$.**

Here $U$ is the least common multiple of the individual divisor
periods of the partitions with $k$ distinct sizes. A different
retained candidate may supply each prime power. The written proof below covers every height and awaits
independent review. The [Lean module](lean/Sparse.lean) verifies selected
lemmas. The [winning formula](RANGE.md) is a separate problem.

| Required power $p^e$, with $F=\lfloor\log_p(k^2+2r)\rfloor$ | Sufficient number of types |
|---|---:|
| $e\ge F+2$ | 8 |
| $e=F+1$ | 11 |
| All powers together, including the lower levels | 15 |

There is a lower bound too. At **32 twos**, only $h=[1]$,
$v=[2,1]$ supplies $17^2$. Its offsets are
$56,54,51,46,39,30,17,0$. The triple $51,17,0$ is the only
three-way match modulo 17 among the twenty candidates. Restricting
to two types loses a factor of 17. The [exact comparison](sparse_checks.py)
also checks that two suffice through 31.

These arguments put the smallest universal limit between **3 and 15**.
The [next result](TYPES.md) rules out three, and a
[different construction](FOUR.md) shows that four suffice.
For fixed limit $m$, at most
$\sum_{a=0}^m\binom{2r}{a}\binom{r}{a}$ lists need consideration.
Choose the types, then positive multiplicities of total at most
$r$. This is a polynomial upper bound. Direct enumeration at
$m=15$ can still be expensive.

## 1. Mark a point or a step

The offsets and step data are

$$
\begin{aligned}
x_i &= k^2-i^2 +\sum_{a\in h,\ a>i}(2a-1)
              +2\sum_{d\in v}\min(d,k-i),\\
g_j &= 1+\#\{a\in h:a=j+1\},\\
c_j &= 2j+1+2\#\{d\in v:d\ge k-j\},\qquad
x_j-x_{j+1}=g_jc_j.
\end{aligned}
$$

The step identity uses the budget. A raise of size $j+1$ excludes
a repeat of size $k-j$ or more. Put $H=\sum h$, $V=\sum v$.
The following operations preserve $H,V$ separately.

* **Mark a point $i$** to keep $x_i$ and the existing multipliers
  $c_{i-1},c_i$.
* **Mark a step $j$** to keep $x_j,x_{j+1}$ and $g_j$.
* **Guard a value $w$** with one mark. If present, mark its point.
  Otherwise mark the consecutive endpoints bracketing it, or the
  first point if $w>x_0$. Strict decrease preserves the absence.
  Values outside $[0,k^2+2r]$ need no guard.

### The regrouping lemma

A cut at $q$ separates costs at most $q$ from those above $q$.
Use these cuts, ignoring irrelevant boundaries except that a cut
at zero keeps the count of all positive entries.

| Mark | If the raise list can matter | Otherwise |
|---|---|---|
| Point $i$ | If $i<H$, cut $h$ at $i$ | Cut $v$ at $k-i-1,k-i$ when $0<k-i\le V$. At $i=k$ cut at zero. |
| Step $j$ | If $j<H$, cut $h$ at $j,j+1$ | Cut $v$ at $k-j-1$ if $k-j\le V$. |

For example, when $i<H$ every repeat is strictly smaller than
$k-i$. Its full cost contributes to $x_i$ and neither incident
multiplier depends on it. When $i\ge H$ no raise affects $x_i$.
The two vertical cuts distinguish repeats strictly above, equal
to and strictly below $k-i$. For a step, either the horizontal
singleton $j+1$ is separated or the single vertical threshold
controls both endpoints.

In each list turn the lowest bin into units of the same total
cost. That bin is empty if there is a cut at zero. In every
higher bin keep the sum and count, replacing the entries by the
floor and ceiling of their average. Both new values remain in
the bin whenever used. The displayed formulas prove that every
mark is preserved at once. One may set aside a specific entry
before balancing and restore it unchanged.

Initially allow one type per list. A single cut adds at most two
types. Two consecutive cuts add at most three since the middle
bin is a singleton. More explicitly, charge capacity one to the
first bin, and at most two, limited by the number of available
integers, to each later bin. Refining by two consecutive cuts
increases this charge by at most three even when cuts coincide
with earlier ones. Thus $m$ marks require at most

$$
2+3m
$$

types, plus one per entry set aside. This is a simultaneous
construction. It works for any prescribed marks without knowing
which candidate wins.

## 2. High powers need at most three marks

Fix a prime $p\le K=k^2+2r$, put $P=p^F\le K<pP$, and write
$\nu$ for its valuation. The saving at a point is

$$
A_i=\max\{\nu(c_j):i=j\text{ or }i=j+1\}.
$$

For a step away from $i$, the score is

$$
T=\nu(|x_i-x_j|)+\nu(|x_i-x_{j+1}|)-\nu(g_j)-A_i.
$$

A marked point and a marked step preserve all four terms.
By the [local period calculation](HALF.md#2-the-exact-extra-exponent-at-one-prime),
a required exponent $e>F$ has a witnessing score at least $e$.
For $e\ge F+2$, any such score suffices. Two marks cost at most
eight types.

For $e=F+1$, choose a class modulo $P$ giving a genuine change in
that calculation. If a higher score occurs, use the previous
case. Otherwise take a point $i$ with score $F+1$ in the class.

* If a child residue modulo $pP$ is empty, there is at most one
  integer in $[0,K]$ that could fill it. Guard that integer.
  The positive gain still competes with an empty child.
* If every child is occupied, each has just one offset. At an
  actual offset the divisor valuation is
  $\sum_{z\ne i}\nu(|x_i-x_z|)-A_i$. This follows by taking
  the limiting value at that offset in the gcd formula.
  For any two offsets in this class the sums are equal. Their
  mutual term is the same and their distances to any third
  offset have equal valuation, since no distance reaches $pP$.
  A genuine change with exponent at most $F+1$ therefore requires
  two distinct savings. Mark a point with saving different from
  $A_i$. The two actual offsets still give different valuations
  after regrouping.

This third mark is sufficient even if previously unmarked points
move into or out of the class. The bound is eleven types.

A small example exercises the fully occupied case. At budget 87 take
$k=12$, $h=[]$, $v=[3,3,1,1,1]$. The three multiples of 81 in
$[0,162]$ all appear. At the offsets $0,81,162$ the divisor
valuations at three are $12,13,13$. The last multiplier is 33,
so index 12 saves one more factor than index zero. Marking
points 0 and 12 and step 11 gives $v=[1,2,2,2,2]$ with the same
three valuations. The fifth power of three survives.

For the diagram, $F=6$ at five. The distances have valuations
2 and 6. Here $g_{127}=1$, and 57 and 59 give $A_{29}=0$.
The [full gcd replay](sparse_figure.py) gives exponents 68 and 67
at widths 407,109 and 94,609 in the first list, and 67 and 66 in
the second. The absolute values change. The shift by a multiple
of $5^7$ still detects the eighth power.

## 3. Comparing two residues one level lower

This is the extra step needed to cover the whole period. Let
$R=P/p$ and assume every step is smaller than $P$. In a fixed
class of widths modulo $R$, cap all valuations at $f=F-1$.
The capped weights $w_z$ are common to the class. Write

$$
S=\sum_z w_z,\qquad
M=\max\bigl(w_0,\max_j(w_j+w_{j+1}-\nu(g_j))\bigr).
$$

For an empty child modulo $P$ the divisor valuation is $S-M$.
For a child containing $x_i$, let $h_i$ count its **other**
offsets. At the width $x_i$ the divisor valuation is exactly

$$
S-f+h_i-A_i.
$$

Indeed the weight of $i$ is removed. Each other hit in this
child contributes exactly one beyond the cap, since all distances
are smaller than $pP$. So two occupied children can be compared
by $h_i-A_i$ alone. For an occupied child against an empty one
the difference is $h_i+M-f-A_i$. We have $M\ge f+A_i$ by using
an incident step whose distance has valuation at most $f$.

Suppose a source has local exponent exactly $F$. There must be
two children in one parent with differing values, and each child
is constant. At least one is occupied.

* **Two occupied children.** Preserve their hit counts and one
  marked representative in each. The comparison is unchanged.
* **One empty child.** Keep it empty. If the other has at least
  two hits, mark two of them. The difference remains positive.
  For a single hit, mark it and one omission attaining $M$,
  either step $j$ or point zero. This preserves a lower bound
  on the new maximum. Any additional hits only help.

The replacement may acquire a larger exponent. In every case
there remain two widths equal modulo $R$ with different divisor
valuations, so its exponent is at least $F$.

### Two short intervals suffice

Assume $2r<k$, $r^2+2r<P$ and $(k+1)r<P$, with $r\ge72$.
Set aside one largest repeat if present. All remaining repeats,
including after balancing, are at most $m=\lfloor r/2\rfloor$.
The only offsets or incident multipliers that can change are at
the ends of the list.

| Indices | Interval containing their offsets |
|---|---|
| $i<r$ | $[k^2-r^2,K]$ |
| $k-i\le m$ | $[0,2km-m^2+2r]$ |

In the middle, all raises are inactive and every unfrozen repeat
contributes its full cost without reaching either incident step.
The frozen repeat's contribution is fixed. Both intervals have
width below $P$, since $m^2\ge r$ here. A specified child modulo
$P$ has at most one possible value in each interval. Guard both
values. This preserves every hit in that child, including $A_i$
at each hit. Hits outside the intervals are already fixed.

Two occupied children therefore need at most four marks. An empty
one needs at most two guards and the other child needs at most
two further marks by the comparison above. With the set-aside
entry the bound is $2+3\cdot4+1=15$.

## 4. Why these cases cover every budget

For each prime take a candidate supplying its largest required
exponent $e$. We may assume $1\le e\le F$ by section 2. Primes
above $K$ contribute nothing. If $r<72$ the list already has at
most 15 types. Sixteen distinct types cost at least
$2(1+\cdots+8)=72$ by splitting the types as evenly as possible.

**Primes above $k$.** Here $F=1$. A size gap divisible by $p$
requires $p=k+1$ and all costs unit raises, already one type.
Otherwise a positive valuation needs two nonadjacent offsets
equal modulo $p$. A lone hit or two adjacent hits can be omitted
for free. Mark those two points. The repeated residue leaves an
empty residue among the $p\ge k+1$ choices. Every omission keeps
a hit in the repeated residue, forcing at least $p$.

For the rest assume $k\ge72$, $p\le k$, $r\ge72$. We explain
which parts of [the base-power proof](HALF.md#3-powers-up-to-the-offset-bound-for-primes-at-most-the-height)
apply even with a smaller surplus. The old assumption on $r$
paid for a single raise. Here we only use that raise when
affordable.

### Powers already supplied by simple lists

A nonadjacent pair in one child and an empty sibling suffice.
Every omission keeps a hit and all weights outside the two
children agree. The same reasoning applies at any depth. At
two, a sibling with at most one hit suffices in the constructions
below. Indeed the largest weight is at least the parent
depth, with each size gap smaller than the parent modulus.
Since every $c_j$ is odd, the maximum saving is the largest
weight, as in [the argument at two](HALF.md#powers-of-two-within-the-list).

* **Square powers $Q=u^2$**. Take $Q=P$ for even $F$, and
  $Q=P/p$ for odd $F\ge3$. If $u<k$, use only unit repeats.
  Positions 0 and $u$ agree modulo $Q$. No other child of the
  parent modulo $Q/p$ can meet the initial square run, because
  the required square would have odd valuation. Only the final
  zero remains. This leaves a missing child for odd primes and
  at most one alternative hit at two. For $u=k$ use two unit
  repeats and $r-2$ unit raises. The odd-prime check is in
  [HALF.md](HALF.md#even-exponents-at-odd-primes). At two,
  positions 2 and $k$ agree, and the interior roots satisfy
  $z^2\equiv4\pmod{k^2/2}$. Dividing by four and factoring the
  difference of two odd squares gives $z/2\equiv\pm1\pmod{k^2/16}$.
  Only $z=2$ fits. The first offset exceeds $k^2$ by $r+2<k^2/2$.
* **$P>k^2$**. The [unit-cost construction](HALF.md#powers-lying-just-above-the-last-square)
  supplies $P$ with the same empty-child checks. It needs only
  $P-k^2\le2r$ and enough units for the index 1 or 2 choice
  when $P-k^2<r$, both automatic here.

We are left with **odd $F=2s+1\ge3$, $P\le k^2$, $e=F$**.
The square-power construction already handles $e\le F-1$.
Here $P>4k$ since $k<p^{s+1}$ and $P>k^{3/2}$. All steps are
smaller than $P$ as they are at most $2k-1+2r$.

Write $u=p^s$ and $J=\sqrt P$. For odd $p$, if
$k\ge(p+1)u/2$, take only unit raises. The two positive indices
$(p-1)u/2,(p+1)u/2$ give a square difference of $P$. In that
parent modulo $u^2$ the other positive indices must be multiples
of $u$. As $k<pu$, the occupied children from positive indices
number at most $(p-1)/2$ by pairing opposite roots modulo $p$.
Index zero can add at most one. An empty child remains.

Next put $j=\lceil J\rceil$, $B=j^2-P$, and use the
[short construction](HALF.md#a-short-construction). It gives a
raise $a\le3\sqrt{2j}+6$ since $B+2\le2j$. If $r\ge a$, pay
for that raise and fill with horizontal units. The distance $P$
and the [odd-prime root count](HALF.md#odd-exponents-at-odd-primes)
or the corresponding check at two use only $a\le r\le k$ and
the bounds on $k,j,a$. Thus two types suffice in this case too.

### Checking the estimates at heights 72 through 127

The cited estimates were written for $k\ge128$. Here are the
details for $72\le k<128$.

* For a square power with $u=k$ at an odd prime, the proof
  uses $Q/p\ge3k$ if the exponent is at least four. For
  $Q=p^2$ it needs only $p=k>3$. At two $u=k$ cannot occur
  in this range.
* For odd $F$, the case $p=3$ forces $F=7$, $k\le80$.
  The pair at indices 27 and 54 already works. At $p\ge5$,
  $R=u^2>k$ as before. If $P>k^2$, the unit-cost argument
  only uses this inequality, the at-most-two root count away
  from zero, and the missing square residue at zero. At two,
  $P>k^2$ gives $K<3P/2$, as required.
* For the short raise when $P\le k^2$, $j\ge37$. Indeed at
  two the odd exponent must be 13, at 5 or 7 we have $s\ge2$,
  and at $p\ge11$ already $p^3\ge1331$. Thus
  $a\le3\sqrt{2j}+6<j$ and $a<54\le r$. Only these bounds on
  $a$ are needed to construct the pair. In the odd-prime root
  count replace the first interval's bound by
  $\max(2,\lfloor(a-1)/u\rfloor)$. At 5 or 7 this is two
  since $u\ge25$. For $p\ge11$ it is at most four. The
  second interval contributes at most two roots. With index
  zero, counting the shared child just once, fewer than $p$
  children are occupied. At two the required separation is
  $x_0-x_a=r+a-1+a^2<4096=P/2$, which follows from $a<54$.
  The same argument with three squares then applies.

### When the raise is too expensive

Now $72\le r<a$ implies $r\le3\sqrt{2j}+5$, so $j\ge250$
and $J>249$. Since $j<J+1$,

$$
r < 4.6\sqrt J
$$

by $3\sqrt{2+2/249}+5/\sqrt{249}<4.6$. This gives $2r<k$
and $r^2+2r<P$. At two, $k+1\le\sqrt{2}J$ implies $(k+1)r<P$.
For odd $p$ the preceding unit-raise case has been excluded,
so $k+1\le(p+1)u/2$. Using $p\le J^{2/3}$ and the increase of
$\sqrt p+1/\sqrt p$ for $p\ge1$ gives

$$
\frac{(k+1)r}{P}
<\frac{2.3(\sqrt p+1/\sqrt p)}{\sqrt J}
\le 2.3(J^{-1/6}+J^{-5/6})<1.
$$

The last inequality follows from $J>(5/2)^6$.
These are exactly the short-interval hypotheses of section 3.
This finishes the proof for every prime. Taking the least common
multiple proves the claim because every replacement is itself
an admissible candidate at the same budget.

## 5. What was checked

From the repository root with Python assertions enabled, run

~~~sh
python3 sparse_checks.py
python3 sparse_figure.py
cd lean
lake build
lake env leanchecker --fresh Sparse
~~~

* [sparse.py](sparse.py) implements the construction for a given
  source. Use `Marks.compress` for arbitrary marks, `high_marks`
  for a high triple and `band_marks` for a pair of children in
  short intervals. A single score one level above $F$ may need a
  different witness if every child is occupied and all savings
  agree. In that case `high_marks` returns `None`.
* [sparse_checks.py](sparse_checks.py) compares the high-power
  rule with 136,770 local periods on 4,879 partitions through
  budget 77. Of 7,976 protected triples, 3,168 changed lists.
  It also checks 108 comparisons at the lower level, 80 against
  an empty child and 28 between occupied children. There are
  44,238 additional base-power checks at heights 72 through 127.
  These computations test the argument and implementation.
  The upper bound has a proof independent of the search.
* [Sparse.lean](lean/Sparse.lean) verifies balancing within one
  interval, the offset and size identities under matching bins,
  the two local preservation lemmas, the comparison arithmetic,
  guarding a missing value and uniqueness in a short interval.
  The global choice and count of marks, the link to periods and
  the universal bound are written arguments.

**Follow-up.** Three types first fail at [2,993](TYPES.md).
The [four-type construction](FOUR.md) allows the marked positions
to move and sometimes changes which list supplies a power.
