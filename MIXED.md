# Can a large raise and a large repeat win together?

At **189 twos** start with the staircase $18,17,\ldots,1$.
Raise the largest nine sizes by one and add another copy of nine.
Move one unit from the raise to the repeat and the divisor picks
up a factor of 23. Move it the other way and it picks up 11.
This happens at the *same* number of pairs.

![Three splits of the extra 18 twos. The 9 and 9 split hits once at each prime. A smaller raise hits twice at 23, a larger raise twice at 11.](figures/mixed.svg)

Here is the pair count from the [published survey](winning-widths.txt).

~~~text
149826367704096962041731198043184299807584366365337674
~~~

A hit means that the offset and pair count agree modulo the
selected prime. Two hits too far apart to omit together guarantee
a factor in the divisor. The equal split beats **all 12,229 rivals**
with divisor 92,160 against a next best of 577,024. The two prime
tests explain the differences in the picture. Checking the full
divisors establishes the win.

There is a general argument. It also works **before** the end of
the row, when the two square stretches are separated by a third.

## Result and scope

Write $b=k(k+1)/2+r$, $0\le r\le k$. A raise of size $a$ increases
the largest $a$ staircase sizes by one. A repeat of size $d$ adds
one extra part $d$. The [cost representation](CORE.md) encodes
each leading partition by a pair of lists of positive costs.

**Claim.** Fix $0<\delta\le1/2$. For all sufficiently large $k$,
take any positive integers $a,d$ with

$$
a+d=r\le k,\qquad \min(a,d)\ge\delta k.
$$

The candidate $X$ with raises $[a]$ and repeats $[d]$ can have a
strictly smaller divisor than **every other leading candidate** at
once. Consequently it gives the unique longest-wait partition on
an infinite progression of pair counts.

For instance, at the last budget of a row every split from a
quarter to three quarters qualifies, once the height is large enough.
The rival lists can be arbitrarily complicated. The target has
exactly one raise and one repeat. We give no numerical starting
height and the result makes no prediction when one cost stays
bounded as the other grows.

A little more follows. For any one prime $p\ge(\log k)^2$, we can
leave the pair count at $p$ completely free. Hence the $p$-part
of this candidate's divisor period divides the least period of
the minimum divisor, by the [free-prime argument](DISPLACED.md#5-why-this-forces-period-factors).
This leaves the small primes unresolved.

The proof below is a written argument awaiting independent review.
[Mixed.lean](lean/Mixed.lean) checks the centre classification and
offset identities. [MixedExample.lean](lean/MixedExample.lean)
checks the arithmetic for the 17 positive splits at 189. The full
finite comparison is in [Python](mixed_checks.py).

## 1. The three square rules

Let $c=k-r$, $t=k-d=a+c$ and put

$$
U=k^2+2r-1,\qquad M=k^2+2d,\qquad D=(k+1)^2.
$$

Here $U$ denotes the upper centre. At index $i$ the
target offset is

$$
x_i=\begin{cases}
U-i^2&0\le i<a,\\
M-i^2&a\le i<t,\\
D-(i+1)^2&t\le i\le k .
\end{cases}
$$

Ignore the common final zero at $k$ when counting centres. The
three lengths are $a,c,d$. When $c=0$, all positive splits use
exactly the same two centres. Any sum of fixed prices for the
centres is then affine in $a$, so it cannot uniquely favour an
interior split. This was the [obstruction in the previous proof](CENTRES.md#5-a-boundary-for-this-method).

At height 18 in the picture $U=359$ and $D=361$. The two rules
give the following pairs of matching offsets.

| Prime | Common hit in the comparison | Additional hit in the rival | When the rival gets both |
|---|---|---|---|
| 11 | $359-2^2=355$ | $359-9^2=278$ | Raise larger than 9 |
| 23 | $361-14^2=165$ | $361-9^2=280$ | Raise smaller than 9 |

The square indices sum to the prime in each row. That is why the
two offsets agree modulo that prime. On the lower stretch the
square index is one greater than the position in the list.

### Which rivals can use these rules?

For an arbitrary rival $Y$, write $H,V$ for the two cost totals,
$H+V=r$. We use the [canonical centre](DISPLACED.md#1-the-centre-remembers-the-shift),
assigning the boundary of a repeat to its new stretch.

* Centre $U$ occurs exactly when the raises form a singleton $[H]$
  and $i<H$. Indeed $U<D$ forces zero shift. Subtracting the
  centre from $k^2+2r$ gives twice the total of the inactive
  raises plus the count of active raises. To get one requires
  exactly one raise, active at $i$. Conversely a repeat costs
  at most $k-H$, so none can be active there.
* Centre $D$ occurs exactly when the repeats form a singleton
  $[V]$ and $i\ge k-V$. The shift must be one and the inactive
  repeat cost zero. The raises have ended by then.
* The interval $H\le i<k-V$ always has length $c$ and centre
  $k^2+2V$. All raises have ended and no repeat is active.

Thus a rival using both outer centres is another single split,
say $[b'],[r-b']$. These are the only rivals which can simply
slide the two boundaries.

### A score with a guaranteed margin

Charge zero for $U,D$, one for $M$, two for any other centre.
Let $z$ count positions of $Y$ outside $U,D$, and $u$ those
outside all three. The excess score over $X$ is

$$
G(Y)=z+u-c\ge0.
$$

Indeed the compulsory middle interval gives $z\ge c$. If $V\ne d$
its centre differs from all three, so $u\ge c$. If $V=d$ but
$Y\ne X$, at least one list fails to be a singleton. Its entire
outer stretch is lost, hence $z\ge c+\min(a,d)$.

This already separates every rival by at least $\min(c,\delta k)$.
When $c$ is small we need an additional way to detect the boundary.

## 2. From the score to a simultaneous divisor bound

Write $d_Y(n)$ for a divisor, reserving $d$ alone for the repeated
size. We seek positive gain $\log(d_Y(n)/d_X(n))$ for all rivals.
All estimates below are uniform as $k$ grows with $\delta$ fixed.
All logarithms are natural. Fix the optional prime $p$ to leave free.

For a prime $q\le2b$ give an offset $x$ the valuation
$v(x)=\min(v_q(n-x),2\lfloor\log_q(2b)\rfloor)$. Its raw cost
is $v(x)\log q$. If $g_i$ is the gap between successive distinct
sizes, the [omission formula](BAND.md#1-most-of-the-offsets-are-consecutive-squares-from-one-centre)
gives the divisor exponent as

$$
\sum_i v(x_i)-\max\left(v(x_0),\max_{i<k}
   \big(v(x_i)+v(x_{i+1})-v_q(g_i)\big)\right).
$$

One omission saves $O(\log k)$ in log weight. Primes above $2b$
do not contribute. At $p$ itself the three target arcs cost
$O(k\log p/p+\log k)=o(k/\log k)$ if $p\le2b$, by the
[single-arc bound](RANGE.md#2-the-initial-cost). All prime sets
and sums below, including the small-prime costs and the weighted
band, exclude $p$.

We will show that the primes through $L=k/\log^4 k$ can supply
the following gain simultaneously, where $S\sim(\log k)/12$,

$$
\boxed{\frac{S}{8}G(Y)-o(k/\log k)\quad\text{or more}.}
$$

The key is to balance the two outer centres to much greater accuracy
than the gain needed against a distant rival.

### Absorb the small primes into the weights

Set $Z=(\log k)^{10}$. Fix any residues at $q\le Z$, for instance
zero. For a centre $B$ let $\alpha_B$ be the sum over these primes
and their capped levels $j$ of $\log q$ times the fraction of
residues $s$ modulo $q^j$ solving $s^2\equiv B-n$.
On a square arc of length $\ell$ the cost is

$$
\ell\alpha_B+O(\log^{11} k),\qquad
0\le\alpha_B=O(\log\log k).
$$

At each level the roots form at most four progressions of step
at least $q^{\lceil j/2\rceil}$, so counting an interval costs
at most four in boundary error. Sum over levels and use the
[prime estimates](BAND.md#4-finding-enough-primes-for-every-offset).

Take the band $\mathcal B$ of primes $k^{1/4}<q\le k^{1/3}$
and let $S=\sum_{q\in\mathcal B}(\log q)/q$. The same estimates
give $S=(\log k)/12+O(1)$. Put

$$
\lambda_U=\tfrac14+\alpha_U/S,\qquad
\lambda_D=\tfrac14+\alpha_D/S,\qquad
\lambda_M=\tfrac18+\alpha_M/S.
$$

Their sum tends to $5/8$. For $Z<q\le L$ choose independently
with uniform higher digits. Outside the band use uniform first
digits too. Inside the band use first-digit probabilities

$$
\frac1q\left(1-\sum_{A\in\{U,D,M\}}\lambda_A\chi_q(A-n)\right),
$$

where $\chi_q$ is the quadratic character, zero at zero.
These are positive for large $k$, sum to one and have bounded
density relative to uniform digits.

### Mean cost on an arc

For an arc $B-s^2$ the complete sum
$\sum_{s\bmod q}\chi_q(s^2+A-B)$ is $q-1$ if $q\mid A-B$ and
$-1$ otherwise. For nonzero difference, count solutions of
$(y-s)(y+s)=A-B$ by the first factor. Thus for a whole number
of blocks of $q$ positions the expected hit probability per
position in the band, averaged along the arc, is

$$
\frac1q\left(1+\frac{\sum_A\lambda_A}{q}
       -\sum_{A\equiv B\bmod q}\lambda_A\right).
$$

A partial block changes the expected cost by $O(\log q)$.
Higher levels have total expectation $O(\ell\log q/q^2)$ at
that prime. For each nonzero difference $A-B=O(k^2)$ the total
weight of primes in the band dividing it is $O(k^{-1/4}\log k)$.

Consequently the band and small primes together give, per
position, a baseline $3S/4$ plus $S/8$ times the price defined in
section 1, up to the errors just stated. For unlisted centres this
is a lower bound, since we can discard their nonnegative small-prime
cost. The three added terms $\alpha_A/S$ are what cancel the actual
small-prime costs of the listed centres. Uniform primes outside
the band have equal expected raw costs in all lists.

### Why a single choice works for all candidates

Every list is a union of $O(\sqrt k)$ arcs since $j$ different
positive costs require at least $j(j+1)/2$ units. The deterministic
errors above sum to

$$
O(\sqrt k\log^{11} k + k^{5/6}\log k+k^{3/4}\log k)
=o(k/\log k).
$$

Apply the [independent sum estimate](CENTRES.md#simultaneous-estimates)
over $Z<q\le L$. On each arc of length $\ell$ a single prime
costs $O((\ell/q+1)\log k)$, with expectation $O(\ell\log q/q)$.
The total variance is $O((\ell^2/Z+\ell)\log^2 k)$. There are
only polynomially many individual arcs, since centres, shifts
and endpoints are integers bounded by $O(k^2)$. The exponential
bound and a union bound therefore give one choice whose error on
every arc is

$$
O(\ell/\log^3 k+(\sqrt\ell+1)\log^2 k).
$$

Summing along a list costs $O(k/\log^3 k+k^{3/4}\log^2 k)$ by
Cauchy–Schwarz. The final zero is common and cancels. The omission
terms through $L$ cost $O(L\log k)=o(k/\log k)$ even by counting
all integers. This proves the boxed gain.

## 3. When the middle is long enough

At all remaining primes $L<q\le k+1$, except any reserved in
sections 4 and 5, choose first digits uniformly subject to
$U-n,D-n$ both being nonsquares. For distinct centres modulo $q$
there are at least $(q-5)/4$ such digits. Expand the product
$(1-\chi_q(U-n))(1-\chi_q(D-n))$ and use the same difference
of squares count for the cross term, then discard the two possible
zeros. If the centres coincide, half the nonzero digits work.
Take the higher digits uniformly.

Only the $c$ middle positions of $X$ can hit. By bounded density
the expected target cost over these primes is at most

$$
O\left(c\sum_{L<q\le k+1}\frac{\log q}{q}\right)
=O(c\log\log k).
$$

Choose an outcome no worse than this expectation. We bound only
the target here, so this works against every rival. Above $k+1$
choose any digit avoiding all target offsets, again skipping the
reserved primes. This is possible since there are $k+1$ offsets.

If $c\ge k/\log^2 k$, reserve no primes. Every rival has
$G(Y)\ge\min(c,\delta k)\ge\delta c$. The gain from section 2
is positive after the new charge and the free-prime cost. This
completes the proof for such $c$.

For the rest of the proof assume $c<k/\log^2 k$. The cost in
this section is now $o(k/\log k)$. In particular before adding
the reserved primes we have a possible loss of only $o(k/\log k)$
against *any* rival, and a gain of order at least $k\log k$
when $z\ge\delta k/8$. We will reserve primes larger than a
fixed positive multiple of $k$.

## 4. Very close cuts

Put $T=\lfloor k/\log^{3/2} k\rfloor$, so $c=o(T)$ and
$T=o(k/\log k)$. First handle all other single splits
$[b'],[r-b']$ with $0<|b'-a|\le T$. Two new offsets suffice
for this entire set.

* For $b'>a$, the rival contains $y_+=U-a^2$ at position $a$.
* For $b'<a$, the rival contains $y_-=D-t^2$ at position $t-1$.

Neither occurs in the target. For $c>0$, $y_+$ lies strictly
between $x_{a-1}$ and $x_a$ since $U-M=2a-1$.
Also $y_-=x_{t-1}+2$ lies strictly below $x_{t-2}$ for large
$k$. For $c=0$, both are strictly between $x_{a-1}$ and $x_a$,
as $D-U=2$ and $a$ grows.

### Enough primes for both offsets

Let $I$ be the indices in $[0,k]$ with distance greater than
$2T$ from $a$. All close splits agree with $X$ there and at
the adjacent positions. The gaps at those positions are one.
Take a single arc $A\subset I$ at the left of length
$\ell=\lfloor\delta k/2\rfloor$. For either new value $y$ the
[prime supply argument](CENTRES.md#supply) gives
$\gg_\delta k/\log k$ different primes $q>\eta k$ dividing

$$
\prod_{i\in A}|y-x_i|
$$

for a sufficiently small fixed $\eta>0$ depending on $\delta$.
For clarity, the log product is at least $2\ell\log k-O_\delta(k)$
by the square gaps. At an odd prime $q$ the valuation is bounded by
$2\ell/(q-1)+O(\log k/\log q)$ by counting square roots at each
level. The prime two costs $O(k)$ in log weight. Thus primes through
$\eta k$ carry at most $2\ell\log(\eta k)+O_\delta(k)$, with the
constant uniform for small fixed $\eta$ at large $k$. Choose $\eta$
to leave at least $k$ in log weight. A larger prime contributes
$O_{\eta,\delta}(\log k)$.

Discard $p$ and every such prime dividing $y-x_i$ outside $I$.
There are only $O_\eta(T)$ exclusions, since the nonzero distances
are $O(k^2)$. This leaves enough to allocate
$\lceil k/\log^2 k\rceil$ distinct primes to **each** of $y_+,y_-$
without reuse. Choose these primes before taking the mirror primes
below.

### What a reserved prime buys

Set the local pair count equal to $y$ modulo the capped power
of its assigned prime. Evaluate the uncapped gcd at the formal
width $y$, which gives the same local valuation. All target hits
are in $I$, with at least one. Every close split retains those
hits. On them it can save no more than the target can, since
the costs there are identical and the target gaps are one.

If the rival also contains $y$, every nonzero product must omit
that zero factor, leaving all the hits in $I$ intact. Indeed even
their neighbours agree with the target, which never contains $y$.
The target can save at least one hit. Therefore each close split
gains us at least $\log q$ at every prime assigned to its new
offset, with no loss at the other assigned primes. This gives
$\gg k/\log k$ overall.

Against an arbitrary rival, the target cost here is
$O_\delta(k/\log k)$, since at $q>\eta k$ each of the three
arcs has only $O_\eta(1)$ hits. We must cover this cost against
more distant rivals with small $z$.

## 5. Detecting which way the boundary moved

If $z<\delta k/8$ and $Y$ is not a single split, it cannot have
both outer centres. By section 1 it has either a prefix with
centre $U$ of length $k-z$ or a suffix with centre $D$ of that
length. These rivals will be caught by the same comparisons as
the distant splits.

We use two disjoint prime intervals. With $\delta$ fixed, each
has length at least $\delta k/2$ and endpoints between fixed
positive multiples of $k$. By the prime number theorem each
contains $\gg_\delta k/\log k$ primes, uniformly in the split.
This follows by subtracting the two prime counts with errors
$o(k/\log k)$ in this range. Discarding $p$ and all the primes
of section 4 preserves that order of magnitude.

A second ingredient is the [interval count for squares](RANGE.md#counting-usable-residues-on-an-arc).
For $e\not\equiv0\bmod q$, in any interval of $h<q$ consecutive
integers the number of $s$ with $s^2+e$ a nonsquare modulo $q$ is

$$
h/2+O(q^{3/4}\log q).
$$

Indeed the cited fourth-moment proof bounds the absolute error
for the count of pairs $v^2=s^2+e$. Each nonzero square gives
two pairs and there are at most two zeros. We use $h$ of order
$T$, which dominates both the error and $c$. Also
$D-U=2(c+1)$ is nonzero modulo all primes in the intervals below.

### A longer upper stretch

Take every available prime in

$$
a+\delta k/4\le q\le2a-\delta k/4.
$$

Choose $i$ in $[a,a+\lfloor T/2\rfloor]$ such that
$i^2+D-U$ is a nonsquare modulo $q$ and put $n=U-i^2$ locally.
Avoid hits on the $c$ middle offsets of $X$. This excludes at most
$2c$ choices of $i$ and the interval count guarantees a choice.

The target suffix has no hits. In the prefix the only hit has
square index $q-i$, strictly inside $[0,a-1]$ and separated
from $i$ by a distance growing linearly with $k$. Indeed $i<q$,
$q-i<a$ and the prefix ends before $i$. This single hit can
be omitted without penalty, so the target divisor is a unit at
this prime.

Any split with $b'>a+T$ has both $i$ and $q-i$ on its upper
stretch. A rival with only the long prefix of length $k-z$ also
has both since $k-a\ge\delta k$. As the two hits are nonadjacent,
the rival divisor keeps a factor $q$.

### A longer lower stretch

Now take every available prime in

$$
k+t-3\delta k/4\le q\le k+t-\delta k/4.
$$

This interval lies above $k+1$ for large $k$ and is disjoint
from the first, since $t\ge a$ and $k-a\ge\delta k$.
Choose $j$ in $[t-\lfloor T/2\rfloor,t]$ with $j^2+U-D$ a
nonsquare, again avoiding the $c$ middle offsets. Set
$n=D-j^2$ locally.

The only target hit has square index $q-j$ in $[t+1,k+1]$,
because $j\le t$, $q>k+1$ and

$$
k-3\delta k/4\le q-j\le k-\delta k/4+T/2 .
$$

It is far from $j$ since $k-t=d\ge\delta k$. A split with
$b'<a-T$ starts its lower square indices at $b'+c+1\le j$.
A rival with only the long suffix starts at $z+1\le j$.
Both therefore hit at $j$ and $q-j$, again paying at least
one factor of $q$ while the target pays none.

### Combining the comparisons

The mirror primes never hurt the target. The appropriate interval
gives $\gg_\delta k$ in log gain to each distant split or rival
with a single long outer stretch. This dominates the possible
$O_\delta(k/\log k)$ cost in section 4. Rivals with
$z\ge\delta k/8$ have already lost by order $k\log k$ at the
smaller primes. Close splits have gained us $\gg k/\log k$
in section 4 against a remaining possible loss $o(k/\log k)$.
Thus every comparison is strict.

The prime sets are disjoint. Combine the chosen residues by the
Chinese remainder theorem. All estimates hold for every residue
at the single free prime $p$. Fixing that residue too gives an
infinite arithmetic progression. On it the target has the unique
largest leading coefficient, so it wins for all sufficiently large
pair counts on the progression. This proves the claim.

## 6. What we checked

The [previous survey](ALL-WINNERS.md) covers every leading
candidate through budget 190. We reuse its width for the equal
split at 189 and check all 12,229 strict comparisons directly.
Within the 17 positive splits the second smallest divisor is
12,165,120, at a raise of ten. The closer rival with 577,024
comes from outside this family.

For the six additional budgets below we tested every positive
single split as a target, including the very small raises and
repeats. Each target was compared to every leading partition at
that budget. The extension does not survey all possible winners
at these budgets or any intervening budgets.

| Height | Twos | Splits checked | Leading candidates |
|---:|---:|---:|---:|
| 19 | 209 | 18 | 17,490 |
| 20 | 230 | 19 | 24,842 |
| 21 | 252 | 20 | 35,002 |
| 22 | 275 | 21 | 49,010 |
| 23 | 299 | 22 | 68,150 |
| 24 | 324 | 23 | 94,235 |

All **123** targets win strictly. A search using local valuations
found the [widths](mixed-widths.txt). Verification needs only
integer arithmetic. Each line gives $k$ followed by one width per
raise $a=1,\ldots,k-1$ in increasing order. The
[checker](mixed_checks.py) calculates divisors by the original gcd
recurrence for all 6,182,650 comparisons. Every width also satisfies
the [actual-win bounds](ALL-WINNERS.md#reading-the-evidence), so
the win holds there and after adding any nonnegative multiple of
the combined divisor period. These examples do not establish a
numerical starting height for the theorem.

The full script also checks the centre counts and both score
inequalities on 1,505,678 target and candidate pairs through
height 18, including the self-comparisons.

~~~sh
python3 mixed_checks.py --example
python3 mixed_checks.py
python3 mixed_figure.py
cd lean
lake build
lake env leanchecker --fresh Mixed
lake env leanchecker --fresh MixedExample
~~~

The next question is whether one can still identify the cuts when
there are **two large raises and a large repeat**. A single upper
centre then ceases to identify the entire list of raises. The
proof above relies on that identification to reduce the remaining
rivals to a single moving boundary.
