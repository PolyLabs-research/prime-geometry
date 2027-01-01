# Four types at and below the offset bound

This completes the [four-type argument](FOUR.md). Suppose that
the largest exponent needed at a prime $p$ is $1\le e\le F$,
where $K=k^2+2r$ and $P=p^F\le K<pP$. We need one list with
at most four cost types whose divisor period contains $p^e$.

## Reducing to odd exponents

Use the [finite check](TYPES.md#4-why-this-is-the-first-loss)
for $k\le76$. Surpluses $r<6$ allow at most three types. For
$p>k$ the same section gives a three-type construction at every
height. Assume $k\ge77$, $6\le r\le k$ and $p\le k$.

The [simple lists in the fifteen-type proof](SPARSE.md#4-why-these-cases-cover-every-budget)
use at most two types. Here is precisely where we use them.

* The square power $p^{2\lfloor F/2\rfloor}$ is supplied by
  unit costs. The case where its square root is $k$ uses two
  unit repeats and $r-2$ unit raises.
* When $P>k^2$, splitting unit costs between the two lists
  supplies $P$. For $\Delta=P-k^2<r$ we have enough units
  for $(\Delta+i^2)/2$ repeats with $i=1$ or $2$ since $r\ge6$.
* For odd $F=2s+1\ge3$, put $u=p^s$, $R=u^2=P/p$. At an odd
  prime with $k\ge(p+1)u/2$ all unit raises work using indices
  $(p-1)u/2,(p+1)u/2$.
* If $P\le k^2$ and $F$ is odd, let $j_0=\lceil\sqrt P\rceil$,
  $B=j_0^2-P$, $w=\lfloor\sqrt{B+2}\rfloor$. Choose $i=w+2$
  or $w+3$ so $i^2-B$ is odd. The
  [short raise](HALF.md#a-short-construction) of size
  $a=(i^2+1-B)/2$ and unit raises supplies $P$ whenever $r\ge a$.

These applications do not need the old lower bound $r\ge72$.
For the last one, the estimates for heights 72 through 127 in
[the earlier proof](SPARSE.md#checking-the-estimates-at-heights-72-through-127)
only need $a<j_0$ and $a\le r$ to build the distance. At larger
heights the same inequalities and root counts apply.

We are left with

$$
e=F=2s+1,\quad P\le k^2,\quad k<pu,\quad
6\le r<a,\qquad r\le3\sqrt{2j_0}+5.
$$

For odd $p$ we also have $k<(p+1)u/2$. All steps are below
$P$, since $4k<k^{3/2}<P$. We call a residue modulo $R$ a
**parent**. It splits into $p$ child residues modulo $P$.
An offset in a specified residue is a hit.

## What needs to survive

If some list has two offsets equal modulo $P$, they cannot be
adjacent. [Balancing their distance](HALF.md#1-preserving-a-distance)
retains the pair in at most three types. An empty sibling in
the same parent forces the desired power, since every omission
leaves at least one of the two hits.

Otherwise **no** list has such a pair. Take a source giving
exponent $F$. In a parent where the divisor valuation varies,
cap the valuations at $F-1$. Write $S$ for their sum and $M$
for the largest saving in the gcd formula with these caps. Every
child is constant since $e=F$. Its valuation is $S-M$ when
empty. For a child containing $x_i$ the
[comparison formula](SPARSE.md#3-comparing-two-residues-one-level-lower)
gives the gain over that baseline as

$$
M-(F-1)-A_i\ge0.
$$

Some gain must be positive. A single omission or a step touching
$i$ saves at most $F-1+A_i$. Thus a step away from $i$ attains
$M$, giving a score at least $F$ since all distances from $i$
have valuation at most $F-1$. The smaller of the two valuations
exceeds $\nu(g_j)$, so $p\mid c_j$ and $p$ is odd. Apply the
[four-type construction](FOUR.md#rebuilding-a-triple). An empty
sibling in the rebuilt parent now suffices. If all children are
occupied with one hit each, two different savings $A_i$ also
suffice by the same formula.

## The prime two

Only the pair case can arise. At two the
[maximum saving](HALF.md#powers-of-two-within-the-list)
in this parent equals the largest individual valuation, because
the $c_j$ are odd and $g_j\le k+1<R$. A child with two hits
gains at least one over baseline, whereas a child with at most
one hit gains zero.

If $k\ge3u/2$, use only unit raises. The positive indices
$u/2,3u/2$ give a distance $P=2u^2$. An ordinary square in
the other child would be $5u^2/4$ modulo $2u^2$, requiring
an odd square congruent to five modulo eight. Only index zero
could supply a hit there.

Suppose $k<3u/2$. The two ends, $i<r$ and $i>k-r$, have
widths at most $r^2+2r$ and $2(k+1)r$. Both are below $R$
except possibly at $u=64$, $91\le k\le95$, $r\ge22$.
Indeed $u\ge64$, and $a-1$ is $27,42,43$ for $u=64,128,256$.
For $u\ge512$, use $r\le3\sqrt{2(\sqrt2 u+1)}+5<u/3$.

In the exceptional range take one repeat of size $k-75$ and fill
with unit raises. Now $x_{11}-x_{91}=8192=P$, $0\le x_{91}<R$
and $K<3R$. The only possible alternative is $x_{91}+R$. It
lies strictly between $x_{75}$ and $x_1$ and would require the
nonsquare $11^2+4096=4217$ on the ordinary run.

Otherwise if each child had two hits, the four offsets would be
an arithmetic progression of step $R$ since $K<4R$. Its middle
two hits must lie on the central square run $r\le i\le k-r$
because each end has width below $R$. Their indices obey
$z_2^2-z_1^2=R$, $z_2<3u/2$. Factoring the power of two gives
only $(0,u)$ or $(3u/4,5u/4)$. Indeed the two factors are powers
of two with product $u^2$, and the next possibility already gives
$z_2=17u/8$. The top hit would exceed the square centre
$C=k^2+2\sum v$ by at least $7R/16>2r$, impossible. Thus
the child opposite a pair has at most one hit.

## Odd primes at least five

We show that every parent in the rebuilt list has an empty child.
On an arc $C'-(i+t)^2$, a hit requires a prescribed square residue
modulo $R=u^2$. Zero requires multiples of $u$. For a nonzero
residue of valuation $2b<2s$, divide by $p^{2b}$ and factor
the difference of the unit squares. The roots belong to two
opposite classes modulo $p^{2s-b}\ge pu>k$.

### Primes at least thirteen

Split the list before each raise size $a$ and before each repeat
threshold $k-d$. This gives at most five disjoint arcs with
strictly increasing shifted indices $i+t$ across the whole list,
where $t$ counts repeats active at $i$. The shifted indices
are below $pu$, because $r\le3\sqrt{2k}+5<0.6k$ for $k\ge77$
and $1.6k<0.8(p+1)u<pu$.

Allow one hit per arc. Extra hits for a zero square residue
require spacing $u$, giving at most $\lfloor k/u\rfloor$ in
total beyond that allowance. Two roots of a nonzero residue
would have to sum to $pu$. At most one arc straddles $pu/2$,
giving at most one more hit. Thus the count is at most
$5+(p-1)/2+1<p$.

### Five, seven and eleven

Let $H=\sum h$, $V=\sum v$ and $C=k^2+2V$. The central positions
$H\le i\le k-V$ have offsets $C-i^2$. The upper end lies
in $[C-H^2,C+2H]$, the lower in $[0,2kV-V^2+2V]$.
Centrally, a parent different from $C$ has at most two hits.
The parent of $C$ has at most $(p+1)/2$, at multiples of $u$.

If $s\ge4$ then $(p+1)r<u$. For $p=5,7$ at $s=4$ use
$a-1=82,111$ respectively. For the rest substitute
$r/u\le3\sqrt{2(\sqrt p+1/u)/u}+5/u$ at $s=5$ for five
and seven, and $s=4$ for eleven. The bound decreases with $s$.
Both ends therefore have width below $R$, adding at most one hit
each. At five, three central hits would include index zero and
hence leave no upper end. This always leaves a child empty.

The remaining parameter choices with $k\ge77$ are as follows.
The upper width stays below $R$. For the last column use
$2kr-r^2+2r$ with $k\le(p+1)u/2-1$ and $r\le a-1$.

| $p$ | $u$ | $a-1$ | Maximum allowed lower hits |
|---:|---:|---:|---:|
| 5 | 125 | 24 | 2 |
| 7 | 49 | 25 | 4 |
| 7 | 343 | 51 | 2 |
| 11 | 121 | 61 | 6 |
| 11 | 1331 | 137 | 2 |

In the parent of $C$, any upper hit equals $C$ itself.
A lower hit has $i^2+2D=mR$ with
$D=\sum_{d\in v}\max(0,d-(k-i))$. If $D=0$ it is still an
ordinary square. Count all ordinary hits among the $(p+1)/2$
multiples of $u$ starting at zero. An upper hit equal to $C$
uses the slot for zero, which then lies outside the central interval.
For $1\le D\le r$ and $j_0-r\le i\le k$, the
[integer check](four_checks.py) leaves only the row $p=7,u=49$
with $m=6,i=120,D=3$. Equivalently try
$i=\lfloor\sqrt{mR-1}\rfloor$ for
$1\le m<((p+1)/2)^2$, since the square spacing exceeds $2r$
there. Thus an empty child remains.

For another parent, allow two central hits and one upper hit in
addition to the last column. Only the first two rows need care.
Two central roots must sum to $pu$ and be divisible by $p^{s-1}$.
Their squares are nonzero multiples of $p^{2s-2}$ modulo $R$.
In the first row this requires a nonzero multiple of 625, excluding
an upper hit since $H\le24$. In the second row the corresponding
multiple is 49, requiring $H\ge7$ for an upper hit. Then
$V\le18$ and $2kV-V^2+2V<3R$. Again fewer than $p$ hits occur.

## The prime three

Here $\sqrt3 u<k<2u$, $s\ge4$, $K<4R$. Except when $u=81$
and $r\ge19$, we have

$$
r^2+4ur<R,\qquad r^2+2r<2R/9.
$$

For $u=81$ use $r\le18$, for $u=243$ use $a-1=13$, and for
$u\ge729$ use $r/u\le3\sqrt{2(\sqrt3+1/u)/u}+5/u$.

### One repeat in the exceptional range

When $u=81$ and $19\le r\le45$, use one repeat $d$ and fill
with unit raises. Here $R=6561$ and $P=19683$.

* For $141\le k\le146$ take $d=k-135$. We get
  $x_{108}-x_{135}=R$, $A_{108}=0$ and $A_{135}\ge1$ since
  $c_{135}=273$. Neither child has a second hit since
  $x_{108}<P$ and $x_{135}+P>x_0$. The savings differ.
* For $147\le k\le161$ take $d=k-142\le19$. We get
  $x_{44}-x_{147}=P$, $0\le x_{147}<R$ and $x_0-x_{44}<R$.
  The only possible alternative values are $x_{147}+R$ and
  $x_{147}+2R$. Both lie strictly between $x_{142}$ and $x_1$
  and require squares $44^2+2R=15058$ or $44^2+R=8497$.
  Neither is a square.

### A full parent has a known central hit

Under the two inequalities, take $r\le i\le k-r$ as the central
interval. In each end band there is at most one hit of a parent,
since its width is at most $r^2+2r$ or $2(k+1)r$. If both
bands have a hit, their difference exceeds $2R$. Indeed the
upper offset is at least $k^2-r^2$ and the lower at most
$2(k+1)r$, with $k+1\le2u$. The difference is less than $4R$,
so it must be $3R$ and they occupy the same child.

At most one positive central index is a multiple of $u$. Two
central hits therefore require a nonzero square residue. Their
indices sum to $3u$ and are multiples of $u/3$ by the opposite
root argument. Since the larger is below $2u$, they must be
$4u/3,5u/3$. This excludes an upper hit, since the parent is
$C+2R/9$ modulo $R$ and the upper offsets lie in
$[C-r^2,C+2r]$, with $C=k^2+2\sum v$.

Thus every parent has at most three hits. A pair in a child leaves
an empty sibling. A full parent needs both central hits and one
lower hit in three different children.

### Rebuild from the central hit

Suppose the transferred triple still gives no change at level $F$.
There are no pairs modulo $P$ and its parent is full with equal
incident savings. They must all be zero. Indeed $I=4u/3$ lies
strictly inside the central interval since $r/u<\sqrt5-2$, and
its two incident multipliers are units. Since $3\mid c_j$,
neither endpoint of step $j$ is a hit. Thus the valuations $m,n$
of the two marked distances are below $F-1$. All hits including
$I$ have the same two valuations and the same score at step $j$.

If $j<I$, keep the raises $j+1$, balance those in $(j+1,I]$,
and spend the rest on unit raises. Since $j>0$ and no repeat
reaches this range, the distances, gap and $A_I$ are unchanged.
This uses at most four types. A full parent for $I$ would need
a third hit at a positive index beyond the central interval on
the same ordinary square arc, contradicting the two-root bound.

If $I<j$, no raise contributes. Some repeat reaches the step,
since otherwise $3\mid2j+1$ and $3\mid I^2-j^2$ are incompatible.
Balance the $t$ repeats of size at least $k-j$ over their sum
and fill with unit raises. This preserves both distances, the
unit gap and $A_I$ since $k-I>r$. Write $D$ for the smallest
balanced repeat. As every repeat is $D$ or $D+1$, the new offsets
at positive positions have the forms

$$
C'-a^2\quad(1\le a<k-D),\qquad
C''-(a+t)^2\quad(k-D\le a\le k).
$$

Both $j,j+1$ lie on the second arc. A full parent for $I$ needs
a third hit $b$ there by the ordinary two-root bound and the
exclusion of upper hits. If the comparison still fails, neither
endpoint is a hit, and $b$ has the same two distance valuations
$m,n$. Put $d=b-j$. The distances are

$$
|d(c_j+d-1)|,\qquad |(d-1)(c_j+d)|.
$$

At most one member of each consecutive pair $d,d-1$ and
$c_j+d-1,c_j+d$ can contribute factors of three. The product
of one member from each pair therefore contains $3^{m+n}$.
Both differences have magnitude at most $D\le r$ and both
sum factors are at most $2k+2r$. This gives the contradiction

$$
P\le3^{m+n}\le r(2k+2r)<3R=P
$$

by $r^2+4ur<R$. The rebuilt list supplies the exponent.

Together with the [higher powers](FOUR.md), this proves the
four-type upper bound. Taking the least common multiple cannot
introduce any new factor because every replacement belongs to
the original set of candidates.
