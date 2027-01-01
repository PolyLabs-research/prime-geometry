# Four types suffice for the combined period

There are two ways to lose a power when simplifying a candidate.
We could change the geometry that produced the power. Or we could
keep that geometry but fill a previously empty residue, hiding
the change in the divisor. The first problem is local. The second
requires looking across the list.

**Theorem (written proof, pending independent review).** For every
budget $b$, the [combined divisor period](TYPES.md) satisfies
$U_4=U$. The number four is best possible by the example at
[2,993](TYPES.md#2-why-every-score-of-twelve-costs-four-types).

It is enough to supply the largest required power of each prime
separately. We can choose different lists for different primes.
For the [winning formula](WINNERS.md), four types first fail at
54 twos. The universal upper bound for the combined period
is a mathematical argument with the stated finite
checks. The [Lean proof](lean/ThreeTypes.lean) concerns the lower
bound.

Use the [notation and score](TYPES.md#1-how-a-triple-gives-a-power)
for height $k$, surplus $r$, prime $p$, $K=k^2+2r$ and
$P=p^F\le K<pP$. For heights through 76 use the
[finite verification](TYPES.md#4-why-this-is-the-first-loss).
For larger heights the proof splits as follows.

| Required exponent | Argument |
|---|---|
| $e\ge F+2$ | Rebuild a single scoring triple using at most four types, below. |
| $e=F+1$ | Also check that the change survives across residue classes. |
| $e\le F$ | [Preserve a pair or rebuild a triple one level lower.](FOUR_BASE.md) |

## Rebuilding a triple

For **any odd prime** the following construction preserves or
improves the score against step $j$ at a remote position $i$.
We only need steps with $p\mid c_j$. This is automatic when the
score exceeds the largest distance valuation, since the smaller
of the two valuations is at most $\nu(g_j)+\nu(c_j)$. Step zero
then requires a repeat of size $k$, already one type. Take $j>0$.

Write $z=k-j$, $y=k-i$, $t=\#\{d\in v:d\ge z\}$ and $A=A_i$.
Balance a sum by replacing a given number of entries by the floor
and ceiling of their average in the right proportions. An empty
group stays empty. We normally spend any spare cost on unit raises,
which change only $x_0$ and $g_0$. We describe the exception at
$i=0$ below.

### Point before the step

Suppose $i<j$. Let $n$ be the count of raises in $(i,j]$, and $H$
their sum. The distance to $j$ is

$$
j^2-i^2+2(H+W)-n,\qquad W=\sum_{d\ge z}\min(d-z,j-i).
$$

* **$t=0$.** Balance the $n$ raises, retain all raises of size
  $j+1$, and discard other costs before filling. There are no
  repeats reaching $i$.
* **$t>0$, $n>0$.** The budget excludes both a raise of size
  $j+1$ and any repeat reaching $i$. Use $t$ repeats of size $z$.
  Balance $H+W$ among $n$ raises. These still lie in $(i,j]$
  since $H+W\le k-tz\le j$.
* **$t>0$, $n=0$.** Keep $f=\#\{d\ge y\}$ repeats of size $y$.
  Balance the others in $[z,y-1]$ at their original sum and count.
  This keeps the right multiplier at $i$. If $i>0$ and
  $\nu(2i-1)>A$, some original repeat extended past $y$. Put
  **all** unused cost on one of the $f$ copies of $y$. Now the
  left multiplier is $2i+1$, a unit modulo $p$. Otherwise use
  the ordinary filler.

For $i=0$ use unit repeats as filler. These are harmless for
$z>1$. If $z=1$ all costs already contribute to one of the two
distances and nothing remains. Thus both distances and $g_j$
persist, and $A_i$ does not increase. Each case uses at most four
types, including the filler.

### Point after the step

Suppose $i>j+1$. Count the $m$ repeats strictly between $y$ and
$z$, and put $W=\sum_{y<d<z}(d-y)$. Write $l$ for the number
of repeats equal to $y$, zero if $y=0$.

**When $t>0$**, no raise above $j$ is affordable. For either
endpoint $b=j,j+1$ the distance equals
$(i+t)^2-(b+t)^2+2W$. Advance both indices by $u=\min(t,y)$.
Use $t-u$ copies of $z-u$, and balance $W$ among $m$ increments,
adding $y-u$ to each. Both effective indices $i+t,j+t$ stay
fixed. The incoming multiplier at the new point is still
$2(i+t+m)-1$. If $y>u$ and $\nu(2(i+t+m)+1)>A$, add one
repeat of size $y-u$. The source then has $l\ge1$, and adding
two to that multiplier makes it a unit. If $y=u$ there is no
outgoing step. Costs have only fallen. Since $t-u$ and $y-u$
cannot both be positive, this needs at most four types with filler.

**When $t=m=l=0$**, balance the raises in $(j+1,i]$, retain the
raises $j+1$ and fill. The distances, step and penalty persist.

**When $t=0$, $m+l>0$**, take the endpoint $b$ giving the larger
distance valuation $M$. Let the $n$ raises in $(b,i]$ have sum
$H$. The distance to preserve is

$$
D=i^2-b^2+2(H+W)-n.
$$

It suffices to keep $D,c_j$ and avoid increasing $A$ or
$G=\nu(g_j)$. Indeed with $s=\nu(c_j)$ the old score is
$M+\min(M-G,s)-A$. If the new gap valuation is $G'$, the other
distance has valuation at least $\min(M,G'+s)$ by subtraction.
This gives at least the old score.

If $n=0$, balance the $m$ increments above $y$ and keep the $l$
copies of $y$. Use only unit raises to fill. This preserves $A$
and sets $g_j$ to one.

Otherwise $H+W\le i$ since at least one repeat costs the base
$y$ in addition to the increments. Set $w=1$ if $\nu(2i-1)>A$
and zero otherwise.

* When $w=1$ we have $m\ge1$. Use one repeat of size $y+1$.
  The incident multipliers are $2i+1$ and, if present, $2i+3$.
  Both are units since $p$ is odd and divides $2i-1$.
* When $w=0$, use a single repeat $y$ only if $y>0$ and
  $\nu(2i+1)>A$. This changes that multiplier to a unit.

Let $n'=1$ for odd $n$, $2$ for even $n$. Balance

$$
H+W-(n-n')/2-w
$$

among $n'$ raises. They lie in $(b,i]$, since $H\ge n(b+1)$,
$W\ge w$ and $H+W\le i$. This gives the required distance and
leaves enough cost for the chosen repeat. The only possible new
gap divisible by an odd prime occurs at $p=3,b=j,n'=2$ with
both raises $j+1$. Equality at the lower bound then forces
$n=2,H=2(j+1),W=w$, so the old gap was also three. With a unit
filler the type count is at most four.

This completes the construction implemented in
[four_types.py](four_types.py). For $e\ge F+2$ the
[local rule](HALF.md#2-the-exact-extra-exponent-at-one-prime)
now proves the theorem. There is no excess at two.

## One level above the distance bound

Assume $k\ge77$, $0\le r\le k$, $K=k^2+2r$,
$P=p^F\le K<pP$ and $p$ an odd prime. Suppose a triple
has score at least $F+1$. We will find a list with at most
four cost types whose period requires $p^{F+1}$.
The construction above supplies a list of at most four types
with a score at least $F+1$. Call its marked point $i$
and its marked step $j$. We first try to use this list directly.

### What cancellation would require

Take the class of $x_i$ modulo $P$. Its $p$ subclasses modulo
$pP$ are its children. An offset in the class is a hit. The local period formula
settles scores above $F+1$. At score $F+1$, an empty child modulo
$pP$ also suffices. If every child is occupied, there are exactly
$p$ offsets in this class. Any two of them give the same sum of
distance valuations at their respective offsets. Their mutual
distance is a multiple of $P$ smaller than $pP$, and distances to
every third offset have equal valuation. Thus a difference between
two incident savings $A$ would already give a change at this level.

Assume henceforth that all $p$ children are occupied and every hit
has the same saving $A_i$. Write $G=\nu_p(g_j)$, $s=\nu_p(c_j)$,
and let $m,n$ be the valuations of the two marked distances.
Then $\min(m,n)\le G+s$ and $\max(m,n)\le F$. Hence
$F+1\le m+n-G-A_i$ implies $s>A_i$. Neither endpoint belongs
to the full class since each has saving at least $s$. In particular,
$m,n<F$, and every hit in the class has those same two valuations
and the same score at step $j$. Also

$$
(p-1)P\le K<pP.
$$

All integers in $[0,K]$ in this class are present because there
is at most one integer in each child. The case $F\le2$ is
already impossible since $m+n\le2(F-1)\le F$.

### Why only 3, 5 and 7 need attention

A list of at most four types splits into at most five disjoint
intervals of positions. Split before index $a$ at each raise size
$a$, and before $k-d$ at each repeat size $d$. On each interval
the offsets equal $B-(z+t)^2$ with fixed $B,t$. For an interval of
length one we may take $t=0$. For longer intervals $t$ is the
common active repeat count on their internal steps.

If $F$ is odd, a fixed residue of a square modulo $P$ has at most
two roots in any interval of length at most $k+1$. For a nonzero
square residue with valuation $2e<F$, divide out $p^{2e}$. The
unit roots are opposite modulo $p^{F-2e}$, so the original roots
lie in at most two classes modulo $p^{F-e}\ge p^{(F+1)/2}>k$.
The zero roots are multiples of $p^{(F+1)/2}$. Hence at most ten
hits occur.

If $F$ is even, temporarily delete the last two positions $k-1,k$.
For any remaining index $z$ on one interval we have $z+t\le3k/2$.
Indeed for an internal outgoing step, $t(k-z)\le r\le k$ and
$k-z\ge2$. At a right endpoint apply the same estimate to its
incoming step. Now any nonzero square residue has at most one
root on that interval for $p\ge11$. A second root would make the
sum or difference of two different effective indices divisible by
$p^{F/2+1}>\sqrt p\,k>3k$. For a zero residue, hits are spaced
by at least $\sqrt P$. Counting one per interval and summing
interval widths, the total including the two deleted positions is
at most $7+\lfloor k/\sqrt P\rfloor<7+\sqrt p<p$ for $p\ge11$.

Thus a full class can only remain at $p=3,5,7$.

### Small surplus

Assume $r\le k/4$. Write $H=\sum h$ and $V=\sum v$ for the
four-type list above. On the central interval

$$
\max(H,1)\le I\le k-V-1
$$

both incident multipliers are unshifted and the offsets equal
$k^2+2V-I^2$. This interval has offset span at least
$(k-r-1)^2-1>P$, since $P\le K/2$ and $k\ge77$.
Its extreme offsets therefore bracket a value in the full class.
That value must appear between them. Use its positive index $I$
as the new marked point. It has the original high score at $j$.

Here is a useful obstruction. No full class can consist of a
top group of at most one hit in $[C-r^2,C+2r]$ together with
ordinary hits $C-a^2$ at positive indices $a\le k$, all below
the top group. Indeed the ordinary part contains at most two hits.
For nonzero square residues use the same opposite-root bound as
above, noting $p^{\lfloor F/2\rfloor+1}>k$ also when $F$ is even.
For zero residues the roots are multiples of $p^{\lceil F/2\rceil}$,
so the number of positive ones is below $\sqrt p\le\sqrt7$.
Consequently a full class would
require $p=3$, one top hit and two ordinary hits at $a<b$
with $b^2-a^2=P$. Factoring $(b-a)(b+a)=3^F$ gives

$$
a^2/P=(3^d+3^{-d}-2)/4
$$

for a positive integer $d$. As $b^2<3P$, only $d=1,2$ fit,
giving $a^2/P=1/3$ or $16/9$. The top hit must equal
$C-a^2+P$, impossible since $a^2-P$ is then either $-2P/3$
or $7P/9$, outside $[-2r,r^2]$. The inequalities use
$P>k^2/3$ and $r\le k/4$.

If $j<I$, no repeat reaches any intervening step. Keep the raises
of size $j+1$, balance the sum of those with $j+1<a\le I$
over the same count, and spend the rest on unit raises. We have
$j>0$ since $s>0$ and no repeat reaches zero. The two distances,
the step gap and the saving at $I$ are unchanged. This uses at most
four types. All positions from $r$ on have offsets $k^2-a^2$.
The earlier positions have span at most $r^2+2r<P$ and are in the
top group of the obstruction with $C=k^2$. For $r=0$ take the
top group to be just position zero. Thus the new witness cannot
cancel.

If $I<j$, no raise affects the distances. Put $z=k-j$,
$t=\#\{d\ge z\}$. We must have $t>0$. Otherwise the step
and $I$ are on one ordinary arc, so modulo $p^{\min(m,n)}$
we have $2j+1\equiv0$ and $I^2\equiv j^2$. Since $j$ is a
unit, one of $2I\pm1$ vanishes to at least that depth,
contradicting the score. Here $g_j=1$.

Balance the $t$ repeats of size at least $z$ over their original
sum. They remain below $k-I$, since $I\le k-V-1$. Spend the
rest on unit raises. Both distances, $g_j=1$ and $A_I$ are
unchanged. Write $D$ for the smallest balanced repeat and $C$
for $k^2$ plus twice the new repeat total. Except for index zero,
the new offsets lie on two arcs. Positions $1$ through $k-D-1$
have offsets $C-a^2$. Positions $k-D$ through $k$ have
offsets $C'-(a+t)^2$, because all repeats are $D$ or $D+1$.
Both $j$ and $j+1$ lie on the second arc.

Suppose the new witness still cancels. Every hit in its class
must have the same saving and valuations as $I$. If a hit lies
at $b$ on the second arc, set $d=b-j$. The two distances have
absolute values

$$
|d(c_j+d-1)|,\qquad |(d-1)(c_j+d)|.
$$

The difference factors $d,d-1$ are consecutive. So are the
sum factors $c_j+d-1,c_j+d$. At most one factor in each pair
can contribute to the valuation. The hit cannot be an endpoint
since those have strictly larger saving. Thus $p^{m+n}$ divides
the product of one nonzero difference and one sum. As the three
positions lie in an interval of width $D\le r$ and
$c_j+d=j+b+1+2t\le2k+2r$, this forces

$$
pP\le p^{m+n}\le r(2k+2r)<k^2\le K<pP.
$$

All hits would now have to be ordinary except possibly index zero,
whose offset is $C$ plus the number of unit raises. The preceding
obstruction applies again.

### Large surplus

Suppose $r>k/4$. We construct a new witness directly. It is enough
to find $1\le i<a\le\min(j,\lceil k/4\rceil)$, $j<k$ with
$p\nmid(2i-1)(2i+1)$, $p\mid2j+1$ and

$$
\nu(j^2-i^2+2a-1)+\nu((j+1)^2-i^2+2a-1)\ge F+1.
$$

Use one raise $a$ and unit raises for all other costs.
The score is at least $F+1$. Positions below $a$ in index order
have span at most $a^2+2r<P$. Among indices $b\ge a$ a hit
in the class of $i$ satisfies $b^2\equiv j^2\pmod p$, so $b$
is a unit. Two such hits would have sum or difference divisible
by $P>2k$, impossible. Therefore at most two of the $p$ children
are occupied.

For $k\ge2700$ put $q=p^{\lfloor(F+1)/2\rfloor}$ and
$L=p^{F+1}/q$. For $F$ odd or $p=3$ take $j=(q-1)/2$.
For even $F$ and $p=5,7$ take $j=(3q-1)/2$.
The band $(p-1)P\le K<pP$ gives $k/4\le j<k$ and
$L\le3(k+1)$. For odd $F$ use $q=L=\sqrt{pP}$.
For even $F$ use $k/\sqrt p<q=\sqrt P<(k+1)/\sqrt{p-1}$
and $L=pq$.

Set $B=j^2\bmod L$. Among the six consecutive integers starting
at $\lfloor\sqrt B\rfloor+2$, choose $i$ with $i^2-B$ odd
and $p\nmid(2i-1)(2i+1)$. The three parity choices are distinct
modulo $p$ and at most two are forbidden. Then

$$
a=(i^2+1-B)/2,\quad i<a\le7\sqrt L+25<k/4.
$$

The first distance is divisible by $L$, the step by $q$, and
$q\mid L$. This gives the required score.

For $77\le k<2700$ the following table checks the same conditions.
The lower bound $k_0=\max(77,\lfloor\sqrt{(p-1)P}\rfloor)$
follows from $K<(k+1)^2$. Each row works throughout its band
because $j<k_0$ and $a\le\lceil k_0/4\rceil$. The last
columns give the two valuations.

| $p$ | $F$ | $k_0$ | $a$ | $i$ | $j$ | $m$ | $n$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 77 | 15 | 3 | 40 | 4 | 5 |
| 3 | 8 | 114 | 15 | 3 | 40 | 4 | 5 |
| 3 | 9 | 198 | 15 | 6 | 175 | 7 | 3 |
| 3 | 10 | 343 | 42 | 3 | 256 | 8 | 3 |
| 3 | 11 | 595 | 42 | 39 | 202 | 9 | 4 |
| 3 | 12 | 1030 | 33 | 21 | 841 | 2 | 11 |
| 3 | 13 | 1785 | 33 | 12 | 1030 | 2 | 12 |
| 5 | 5 | 111 | 14 | 11 | 62 | 4 | 3 |
| 5 | 6 | 250 | 9 | 6 | 137 | 5 | 2 |
| 5 | 7 | 559 | 39 | 36 | 437 | 3 | 5 |
| 5 | 8 | 1250 | 54 | 24 | 312 | 5 | 4 |
| 7 | 4 | 120 | 7 | 1 | 73 | 2 | 3 |
| 7 | 5 | 317 | 26 | 12 | 129 | 1 | 5 |
| 7 | 6 | 840 | 19 | 9 | 766 | 1 | 6 |
| 7 | 7 | 2222 | 56 | 41 | 1284 | 7 | 1 |

This settles the higher powers. Continue with the
[proof for powers at or below the bound](FOUR_BASE.md).

## Replay and scope

~~~sh
python3 three_types.py
python3 four_types.py
python3 four_checks.py
~~~

* [three_types.py](three_types.py) and the
  [ten-budget argument](TYPES.md) handle heights through 76.
* [four_types.py](four_types.py) tests the score construction
  on 318,586 congruent triples through height 13, including
  24,669 scores above $F$. It also tests 7,200 arbitrary triples
  and 1,312 high scores in larger samples through height 1,024.
  These are checks of the implementation. The construction in
  the proof works for arbitrary heights.
* [four_checks.py](four_checks.py) reads the fifteen rows above,
  checks that they cover the required bands, and verifies their
  scores. It checks the lower hits in the five small rows of the
  base proof and evaluates all 597 exceptional witnesses at two
  and three directly with the divisor valuation formula.

The [Lean module](lean/ThreeTypes.lean) proves the obstruction at
height 76 and checks the two example geometries there. The upper
bound and its connection to actual periods remain written proofs.
