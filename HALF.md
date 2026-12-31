# Can we discard every candidate without a long stretch of squares?

At **64 twos**, only two of 300 candidates need the full factor
$3^7=2187$. Both have a square stretch of five positions. Neither
has six. There are eleven positions in each list. Could we always
keep the combined period by asking for just half, rounded down?

![At budget 64 the highlighted offset 108 competes with the adjacent pair 27 and 0. A shift of 729 changes the divisor exponent at three.](figures/half.svg)

The first five entries are $117-i^2$. Further down, the neighbouring
offsets 27 and 0 account for seven factors of three between them.
The candidate can omit those two neighbours or omit 108 along with
a neighbour. At the first width these choices tie. At the second,
omitting 27 and 0 saves one more factor. The divisor changes even
though the step of 729 exceeds every distance in the list.

This is the main difficulty with the [half-length rule](DISPLACED.md#6-a-finite-test-of-how-much-geometry-is-enough).
Any one pair distance can be preserved. A period can also depend
on three offsets acting together.

## Results

For $b=T_k+r$, $T_k=k(k+1)/2$ and $0\le r\le k$, consider the
partitions of $b$ with $k$ distinct sizes. Each candidate has
$k+1$ offsets $x_0>\cdots>x_k=0$. Keep it if it has an interval
of at least $L=\lfloor(k+1)/2\rfloor$ consecutive positions with

$$
x_i=B-(i+t)^2
$$

for fixed $B$ and nonnegative integer $t$. Count both endpoints.
Let $U$ be the least common multiple of all candidate divisor periods
and $U_L$ the same quantity for the retained candidates.

**The general equality $U_L=U$ is open.** The following results
narrow the question.

* **Finite verification.** Equality holds for every budget from
  1 through **702**. The [table](half.csv) covers 50,461,970 candidates
  including 3,493,854 discarded by the test.
* **For any height**, each distance between two specified positions
  occurs at those same positions in a retained candidate.
* **For any height**, $U_L$ retains the full exponent at 2 and
  at every prime $p>k$. For odd primes $p\le k$, write
  $K=k^2+2r$. We obtain
  $v_p(U_L)\ge\min(v_p(U),\lfloor\log_p K\rfloor)$.
* **Exact remaining test.** Only odd primes $p\le k$ with a required
  power larger than $K$ can matter. Section 2 gives a test for the
  extra exponent using triples of offsets. It includes the case
  where all lifts of a residue are occupied.

These claims concern the **combined** period. The separate
[winning formula problem](RANGE.md) asks whether the minimum or
the winner still reveals every factor of $U$. The 702-budget check
does not extend the survey of winners beyond 190.

The general arguments below are written proofs awaiting independent
review. They use finite checks at the stated small heights. The
[Lean module](lean/HalfLength.lean) proves selected lemmas and the
calculation in the figure.

## 1. Preserving a distance

Use the [horizontal and vertical costs](CORE.md). A horizontal cost
$a$ raises the first $a$ sizes. A vertical cost $d$ adds a copy of
part $d$. The positive costs total $r$. Their maxima, with empty
maxima zero, will be called $a_*,d_*$. The ordinary square run from
$a_*$ to $k-d_*$ has $k+1-a_*-d_*$ positions. In particular

$$
r\le k+1-L \quad\Longrightarrow\quad U_L=U
$$

since the test removes nothing. Sections 3 and 4 therefore focus on
$r\ge k+2-L$.

Fix $i<j$ and put $s=k-j$. Count the $n$ horizontal costs in
$(i,j]$ and write $H$ for their sum. Count the $m$ vertical
costs exceeding $s$ and put

$$
W=\sum_{d>s}\min(d-s,j-i).
$$

All other costs have no effect on this distance. The
[offset identity](CORE.md#why-the-cutoffs-are-exact) gives

$$
x_i-x_j=j^2-i^2+2(H+W)-n,\qquad H+W+ms\le r.
$$

To balance a sum among a positive number of entries, use the two
integers on either side of the average in the needed proportions.

* If $n>0$, balance $H+W$ among $n$ horizontal costs. All are
  in $(i,j]$. The upper bound follows from $H\le nj$ when
  $m=0$ and from $H+W\le k-s=j$ otherwise.
* If $n=0$ and $m>0$, balance $W$ among $m$ entries, then add $s$
  to each to give the vertical costs. They lie in $(s,k-i]$.
* With neither kind present there is nothing to balance.

Spend the remainder on unit horizontal costs if $i>0$, or unit
vertical costs if $i=0$ and $j<k$. When $i=0,j=k$ there is no
remainder. This preserves the distance exactly.

With two or more balanced entries the largest is at most
$\lceil k/2\rceil$. If any unit fillers are needed it is at most
$\lceil(k-1)/2\rceil$. The ordinary run therefore has at least $L$
positions. The same holds with only fillers. With one horizontal
cost $a$, the intervals $[1,a-1]$ and $[a,k]$ work for horizontal
fillers, and $[0,a-1]$ and $[a,k-1]$ for vertical fillers.
Their lengths sum to $k$. With one vertical cost $d$, the two
intervals $[1,k-d]$ and $[k-d,k]$ work for horizontal fillers,
and $[0,k-d]$ and $[k-d,k-1]$ for vertical fillers. The second
interval uses shift one. Ignore empty intervals. At least one run
has length at least $\lceil k/2\rceil=L$ in every case.

## 2. The exact extra exponent at one prime

Let $g_j$ be the difference of the distinct sizes at positions
$j,j+1$, using zero for the last size. By the [step formula](CORE.md#lower-bound),

$$
x_j-x_{j+1}=g_j c_j,\qquad
c_j=2j+1+2\#\{d\text{ vertical}:d\ge k-j\}.
$$

Indeed $g_j>1$ requires a horizontal cost $j+1$, which excludes
any such vertical cost by the budget. The odd numbers $c_j$
increase strictly. Fix a prime $p$ and write $v=v_p$.
The [gcd formula](BAND.md#1-most-of-the-offsets-are-consecutive-squares-from-one-centre)
says that for $w_i=v(n-x_i)$ the exponent of the divisor is

$$
\sum_i w_i-\max\{w_0,\ \max_j(w_j+w_{j+1}-v(g_j))\}.
$$

Here $0\le x_i\le K$, so primes greater than $K$ contribute
nothing. For $p\le K$ put $F=\lfloor\log_p K\rfloor$ and $P=p^F$.
Fix an index $i$. Write $d_{ij}=v(|x_i-x_j|)$ for $j\ne i$.
Define

$$
\begin{aligned}
A_i&=\max\big(\{0\}\cup\{v(c_j):i\in\{j,j+1\}\}\big),\\
B_i&=\max\big(\{0\}\cup\{d_{ij}+d_{i,j+1}-v(g_j):i\notin\{j,j+1\}\}
                 \cup\{d_{i0}:i\ne0\}\big),\\
E_i&=\max(0,B_i-A_i-F).
\end{aligned}
$$

The last set in $B_i$ is empty at $i=0$. It cannot itself cause
an excess. The maximum $A_i$ measures how much more can be saved
when omitting $i$. The maximum $B_i$ measures how much can be
saved while keeping it.

**Rule.** Group indices by $x_i\bmod P$. In each group take
$e=\max E_i$. Replace $e=1$ by zero if the group contains $p$
indices and all $p$ have $E_i=1$. The maximum of the resulting
values is the exact excess of the local period exponent over $F$,
taken as zero if the exponent is at most $F$.

To prove this, fix one class of widths modulo $P$. Truncate all
valuations at $F$ to get a common baseline. Each of the $p$ lifts
modulo $pP$ contains at most one offset, since $pP>K$. An empty
lift gives the baseline. In a lift containing $x_i$, only its own
valuation can exceed $F$. For all other entries the valuations are
exactly $d_{ij}$. Put $S=\sum_{j\ne i}d_{ij}$ and $w_i=F+t$.
The divisor exponent is

$$
\min(S-A_i,\ S+F+t-B_i).
$$

Thus the increase from baseline is $\min(t,E_i)$, also valid at
the formal offset by taking the limiting value. If $e\ge2$, compare
$t=e$ with $t=e-1$ in the same lift. If $e=1$, the only way every
lift can give the same increase is the exceptional case in the
rule. No larger exponent is needed. Classes without offsets are
constant. This proves the rule. A test using $p$-adic valuations
here detects exactly the $p$-part of the period, since each
prime contributes a function of its own prime-power modulus and
the divisor recovers every one of its prime valuations.

A triple exceeding $F$ must have
$\min(d_{ij},d_{i,j+1})>v(g_j)$, since either valuation alone
is at most $F$. Thus $p\mid c_j$. In particular **2 can never
produce an excess**. A second useful bound is obtained by replacing
$F$ in the truncation argument by the maximum valuation of an actual
pair distance for this candidate. Consequently its local period
exponent is at most

$$
\max\left(\max_{i<j}d_{ij},\ \max_i(B_i-A_i)\right).
$$

In the figure $p=3$, $F=4$, $i=3$, $j=9$. The two differences
$108-27=81$ and $108-0=108$ have valuations 4 and 3. Here
$g_9=1$, $A_3=0$ and $B_3=7$. The three extra powers raise the
local period from the scale $3^4$ to $3^7$.

## 3. Powers up to the offset bound for primes at most the height

Assume $k\ge128$ and $r\ge k+2-L$. We will produce a retained
candidate whose local period is divisible by $P$ for each $p\le k$.
Section 5 covers smaller heights. The choice can depend on $p$.

One useful test is to find two nonadjacent indices having the same
offset residue modulo $P$ and another residue modulo $P$ in the
same class modulo $R=P/p$ containing no offset. Compare widths
in these two residues. Every product can omit at most one of the
specified pair. At least one valuation therefore decreases in
every product, and none increases. The divisor exponent strictly
decreases. This forces $P$ in the local period.

### A short construction

Given $0\le B\le2k$, set $s=\lfloor\sqrt{B+2}\rfloor$ and
choose $i=s+2$ or $s+3$ to make $i^2-B$ odd. Then

$$
a=(i^2+1-B)/2,\qquad i<a,\qquad
a\le3s+6,\qquad 2a+2\le k.
$$

The last inequality follows from $s\le k/8+1$ and $k\ge128$.
Take one horizontal cost $a$ and spend the remainder on horizontal
ones. Given $j\ge a$, the distance from $i$ to $j$ is $j^2-B$.
The run from $a$ to $k$ is long enough.

### Powers lying just above the last square

If $P>k^2$, put $\Delta=P-k^2$. Use $V$ vertical ones and
$r-V$ horizontal ones. For $1\le z<k$ the offsets are
$k^2+2V-z^2$, and $x_0=k^2+r+V$. The positions $1,\ldots,k-1$
form a run.

* If $\Delta\ge r$, take $V=\Delta-r$. Then $x_0=P$.
* Otherwise take $i=1$ for odd $\Delta$ and 2 for even $\Delta$,
  and set $V=(\Delta+i^2)/2$. Then $x_i=P$ and $V\le r$.

In both cases $x_k=0$. For $p=2$ the only other lift modulo $P$
has at most one hit, since $K<3P/2$. We give the comparison at
2 below. For odd primes the empty-lift check is given after the
next construction.

### Powers of two within the list

If $p=2$ and $P\le k^2$, use the short construction with
$j=\lceil\sqrt P\rceil$ and $B=j^2-P$. We have $P>K/2$,
$j>k/2$, and $B+2\le2j$. Thus $a\le3\sqrt{2k}+6<7k/16$.
The distance $x_i-x_j$ is $P$. Since
$x_0-x_a=r+a-1+a^2<P/2$, any hit in the other lift must be
at $x_i-P/2$ or $x_i-3P/2$, both in the ordinary square region
if present. Two hits would give three squares in progression
with common difference $P/2$, centred on $j^2$.

No three distinct integer squares have common difference a power
of two. Difference one is excluded modulo four. For an even
difference the three roots have equal parity. Divide out four
if all are even. For odd roots, the sum and difference of two
successive positive roots must both be powers of two. Since their
common divisor is two, the smaller factor must equal two. Both
successive root differences would be two, giving unequal square
differences.

On the class modulo $R$ containing the pair, the divisor exponent
at 2 equals $\sum w_i-\max w_i$. Indeed
$v_2(g_j)=v_2(x_j-x_{j+1})$ absorbs at least the smaller valuation
in any adjacent pair. A largest entry has valuation at least $F-1$.
Its neighbours have strictly smaller valuation because
$g_j\le k+1<R$ and $c_j$ is odd. With either neighbour the saving
is therefore exactly the largest entry. This also holds for the
baseline truncated at $F-1$. The lift with two hits gains at least
one, and the lift with at most one gains zero. This proves the
claim at 2 in both constructions.

### Even exponents at odd primes

If $P=p^{2s}$ then $j=p^s\le k$ since $K<(k+1)^2$.
For $j<k$ take only vertical ones. The first $k$ offsets follow
$A-z^2$ with $A=k^2+2r$. Use indices 0 and $j$. The $p-1$
alternative residues for $A-n$ are nonzero multiples of $R$
modulo $P$ and have odd valuation. None is a square. At most one
can contain the last offset zero.

For $j=k$ take two vertical ones and $r-2$ horizontal ones.
Then $x_2=P$, $x_k=0$. Middle entries divisible by $R$ require
$z^2\equiv4\bmod R$, hence $z\equiv\pm2$. For $s\ge2$ we have
$R\ge3k$, leaving only $z=2$ and excluding $x_0=P+r+2$.
For $s=1$ the prime is $k\ge128$. The other root and $x_0$ can
block at most two of the $p-1$ alternatives.

### Odd exponents at odd primes

Here $F=2s+1$ with $s\ge1$ since $p\le k$. We have
$R=p^{2s}$ and $k<p^{s+1}\le R$. We use an elementary root count.
For $z^2\equiv u\bmod R$, either $u$ is zero modulo $R$ and
$p^s\mid z$, or the valuation of $u$ is even, say $2e<2s$,
and solutions are in at most two opposite classes modulo
$p^{2s-e}\ge p^{s+1}>k$. To see this, divide out $p^{2e}$
and factor the difference of two unit squares. At most one of the
sum and the difference of the roots can be divisible by the odd
prime.

First suppose $P\le k^2$. Take $j=\lceil\sqrt P\rceil$ and
$B=j^2-P$ in the short construction. Here $j>k^{3/4}\ge38$,
so $a\le3\sqrt{2j}+6<j$. The two selected offsets differ by $P$.
The other offsets in their class modulo $R$ must satisfy

$$
z^2\equiv i^2\pmod R\quad(1\le z<a),\qquad
z^2\equiv j^2\pmod R\quad(a\le z\le k),
$$

apart from $x_0$. For $p\ge5$ we have $p^s\nmid j$, since
$p^s(\lceil\sqrt p\rceil-\sqrt p)>1$. This follows from the
difference of squares and $p>2\sqrt p+1$ for $p\ge7$, with 5
checked directly. Thus the second interval has at most two roots.
The first has at most $\max(2,\lfloor p/2\rfloor)$ since
$a\le k/2$. Including $x_0$ and counting the shared lift of $i,j$
only once, at most $\lfloor p/2\rfloor+2<p$ lifts occur.

For $p=3$ we have $s\ge4$ and $R>27k$. The first interval gives
just $i$ since $a^2<R$ (use $a\le3\sqrt{2k}+6$).
Also $x_0-x_i<4k<R$. In the second interval $3^{s-1}$ cannot
divide $j$, since $\sqrt P/3^{s-1}=3\sqrt3$ and rounding up
changes this ratio by less than $1/27$. The root modulus is
therefore at least $3^{s+2}>2k$, leaving only $j$.

Finally suppose $P>k^2$ and use the construction above with
$\Delta$. In the second case $x_i=P$, so the middle roots are
$\pm i$ modulo $R$ since $i=1$ or 2. With $p\ge5$ there is room
for an empty lift even after including $x_0$. At 3 only $i$ occurs
and $0<x_0-P<R$. In the first case $x_0=P$, and the middle roots
satisfy $z^2\equiv -(r-V)\bmod R$. If $r=V$, the residues after
dividing by $R$ are negatives of squares modulo $p$, leaving a
missing value. Otherwise there are at most two roots, which
suffices for $p\ge5$. At 3 we have $0<r-V\le k<3^{2s-2}$, so
the root modulus exceeds $2k$ and there is at most one root.
In all cases there is an empty alternative lift.

## 4. Every prime larger than the height

Now let $k\ge37$ and $p>k$. Assume $p\le K$ and continue to take
$r\ge k+2-L$. Since $K<(k+1)^2$, here $F=1$. Every local period
divides $p^2$ by section 2. A nonadjacent congruent pair forces
at least $p$, since the repeated residue leaves another residue
empty among the $p\ge k+1$ choices. Sizes with a gap divisible by
$p$ are possible only when all $k$ costs are horizontal ones and
$p=k+1$. That candidate already has a run of length $k$.
For all other candidates a single hit or two adjacent hits can
always be omitted for free. Thus any factor $p$ occurring in $U$
survives, by the distance result in section 1.

### The interval $k<p\le2k+1$

In this range we can force $p^2$ directly. Set $t=0$ except
at $p=2k+1$, where $t=1$. Put $j=(p-1)/2-t$.
For $k\ge128$ use the short construction with $B=j^2\bmod p$,
but spend $t$ of the spare units as vertical ones. Then

$$
i<a<j,\qquad x_i-x_j=j^2-B,\qquad x_j-x_{j+1}=p.
$$

The aligned interval from $a$ to $k-t$ suffices.
[Lean proves this triple construction](lean/HalfLength.lean)
even without primality. For $37\le k<128$, the check in section
5 directly finds $1\le i< a\le\min(j,\lfloor k/2\rfloor-t)$ with
$i+1<j$ and $p\mid j^2-i^2+2a-1$.

In either construction the only step divisible by $p$ is step
$j$, and $g_j=1$. Indeed every size gap is smaller than $p$ and
the odd multipliers strictly increase through $p$, never reaching
$2p$. The remote index has $A_i=0$ and $B_i=2$. Section 2 forces
the extra exponent. The lift exception cannot occur, since even
the two endpoints of the step have $A\ge1$ and no excess.

### Larger primes

Suppose $p>2k+1$ and a candidate needs $p^2$. By section 2
some $i$ has $A_i=0$ and there is a step $j$ away from $i$
with both endpoints congruent to $x_i$ modulo $p$. The multiplier
$c_j$ must equal $p$ because $c_j\le4k-1<2p$. It is unique.

Write $s=k-j$ and let $t$ be the number of repeats of size at
least $s$. Since $p=2k-2s+1+2t$, we have $t>s\ge1$ and
$ts\le r$. In particular $g_j=1$. An index below the step
cannot be the remote hit. Indeed if $i=j+1+l$ with $1\le l<s$,
the distance $x_{j+1}-x_i$ is $lp$ plus a positive correction.
The correction is at most

$$
l(l+1)+2(r-ts)\le s(s-1)+2(k-ts)<p.
$$

The first term sums the further odd-step increments. Each remaining
repeat adds at most twice its cost. No horizontal step can occur
there because the budget already includes a repeat of size $s$
or greater.

It follows that $i<j$. We now rebuild the triple while producing
a long run. With $n,H,W$ as in section 1, write

$$
x_i-x_j=j^2-i^2+C,\qquad C=2(H+W)-n,\qquad
H+W+ts\le r.
$$

We use $t$ repeats of size at least $s$. To add an even correction
$2Z$ at index $u<j$, balance $Z$ extra units among these repeats.
This works when $0\le Z\le t(j-u)$ and costs $ts+Z$. The step
at $j$ stays $p$. Unit raises can fill out the budget if $u>0$.

* **Index zero.** Put $V=ts+W+H-n$. Use $n$ unit raises and
  $t$ balanced repeats totalling $V$. Since $V\le k$ each
  repeat fits at index zero. This gives correction $C$.
  Any leftover cost goes on vertical ones, which are inactive
  at step $j$ if $s>1$. For $s=1$ there is no leftover since
  every cost contributes to the count or sum.
* **Positive index and even $n$.** Take $u=i$ and $Z=C/2$.
  For $n=0$ the capacity bound follows from the original repeats.
  Otherwise $2(i+1)\le H\le H+W\le k-ts\le j$, giving
  $Z\le j\le t(j-i)$.
* **Odd $n$ and $i\ge2$.** Use $u=i-1$ instead and
  $Z=(C-2i+1)/2$. This exactly compensates for the change of
  square. Here $2i+1\le C$ and $Z\le j-i$.
* **Odd $n$ and $i=1$.** Use one horizontal cost 2 and
  $Z=(C-3)/2$, keeping index 1. This is nonnegative and at most
  $j-2$. The total $2+ts+Z$ is at most $r$.

In the first three cases all raises are units. Since $t\ge2$,
the largest balanced repeat is at most $\lceil k/2\rceil$, or
$\lceil(k-1)/2\rceil$ when a raise is present. The ordinary run
suffices. In the last case the largest repeat is at most
$\lceil(k-2)/2\rceil$. The only way the ordinary run can be
too short is for odd $k$, $t=2$ and $ts+Z=k-2$. Then use
two unit raises in place of the cost 2 and compare index zero
instead of 1. Its horizontal correction is 2 instead of 3,
exactly offsetting the change of square. This gives the required
run too.

All four constructions preserve the distance to $x_j$ and the
step $p$ at $j$. No other step can be divisible by $p$ by strict
increase of the odd multipliers. The remote index therefore has
$A=0$ and the same triple again forces $p^2$.

## 5. Verification and the remaining question

For heights 1 through 36 the [C++ verifier](half_period.cpp)
enumerates every pair of cost lists. It reads lengths from actual
successive odd drops and treats each prime separately.

1. On discarded candidates it takes the maximum of the upper
   bounds in section 2. Only primes dividing a step multiplier
   can exceed the pair bound.
2. On retained candidates it tries shifts from an offset by
   $\pm p^{e-1}$, using the full gcd-product valuation. A change
   proves divisibility of the local period by $p^e$.
3. It reports success only if those witnessed powers cover every
   upper bound from the discarded set. An unsuccessful search
   would be inconclusive.

The [CSV](half.csv) counts primes tested against a nontrivial upper
bound and gives the largest individual power required by that check.
The last column is one when nothing needs checking. It is possible
for a retained candidate to require a larger power. At 64, for
example, the discarded candidates require at most $3^6$ at three,
while a retained candidate needs $3^7$.

For heights 37 through 127 the [Python checks](half_checks.py)
supply the finite cases used in the general proofs. There are
87,349 checks of $P$ at primes $p\le k$ for the relevant surpluses
and 1,466 constructions for $k<p\le2k+1$. These checks address
the stated factors. They leave the extra odd prime powers in
section 2 open at these heights too. A separate comparison checks
the excess formula against 136,770 local periods calculated with
the [earlier residue algorithm](divisor_periods.py).

~~~sh
python3 half_checks.py --full --jobs 8
python3 half_figure.py
cd lean
lake build
lake env leanchecker --fresh HalfLength
~~~

The full replay needs a C++17 compiler. Omitting the full option
runs the table consistency checks, the comparison with local
periods and the finite cases of the proof. The Lean scope is
listed in the [proof guide](lean/README.md).

**Remaining question.** For an odd prime $p\le k$, can a discarded
candidate attain a strictly larger positive excess in section 2
than every retained candidate? Preserving a distance alone does
not preserve the savings from the neighbouring pair. The next
step is to control the two distances to that pair together with
the saving $A_i$ at the remote index.
