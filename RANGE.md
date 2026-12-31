# Can two positions of overlap protect the period?

At 26 twos, neighbouring groups share one position. The
[winning formula loses a factor of three](OVERLAP.md). What if
every neighbouring pair has two positions in common, so that the
groups agree on an entire step of the square pattern?

The budget counts spare twos in the [prime-pair walk](README.md).
Each leading partition offers a polynomial divided by a periodic
integer. At a given width, meaning the number of pairs in the walk,
the smallest divisor wins, with coefficient order breaking ties.
The combined period tracks all these divisors. We want to know when
the winner alone still needs that entire period.

Write $b=T_k+r$, $T_k=k(k+1)/2$ and $0\le r\le k$.
The [overlap length](CORE.md) is $k-r$ when there are at least two
groups. The question for complete budgets is whether the winning
formula needs the entire combined period whenever $r\le k-2$.

**The two-position conjecture remains open.** The argument below
widens the range at the start of each sufficiently large row.
The [earlier argument](BAND.md) used a separate supply of primes for
every possible new offset. That becomes too expensive. Here a short
list of individual comparisons handles close rivals, and long
stretches of consecutive squares let us handle many other rivals
at once.

The [next argument](DISPLACED.md) uses the displaced stretches
directly. It protects a family of candidate periods near the other
end of a row, even when the shared middle has disappeared.

## What the finite survey says

![Rows arranged by overlap. Through budget 190 all 136 nontriangular budgets with at least two shared positions keep the full period.](figures/range.svg)

Read from left to right, starting at the end of each triangular row.
At height 6 the last three budgets are 27, 26 and 25. At 27 the
groups are disjoint at their guaranteed positions, at 26 they share
a position with each neighbour and at 25 they share a complete step.
Only 25 needs the full period.

The [first survey](losses.csv), [extension to 120](losses-extension.csv)
and [70 additional budgets](losses-range.csv) together give this count.
The 19 triangular budgets have only one candidate each.

| Positions shared by neighbours | Nontriangular budgets tested | Full period | Exceptions |
| :--- | ---: | ---: | :--- |
| None | 18 | 16 | 9, 27 |
| One | 17 | 16 | 26 |
| Exactly two | 16 | 16 | None |
| Three or more | 120 | 120 | None |

All four new cases with exactly two shared positions, **133, 150,
168 and 187**, keep the full period. This is a finite check of the
conjecture. The proof below covers a different range.

## The result and its limits

**Theorem (written proof, awaiting independent review).** For all
sufficiently large $k$ and every integer

$$
0\le r\le k^{0.51},
$$

the minimum divisor has the full combined period $U$ of all leading
partition divisors. So does the eventual winning polynomial.

The exponent improves on the previous $c\sqrt{k}/\log k$.
It is a convenient choice for the estimates below, with no claim of
optimality. There is no explicit starting height. In particular this
argument still uses a long common interior and does not reach the
two-position boundary for large $k$.

We prove the stronger assertion from [the earlier proof](BAND.md).
For **every** target $X$ and **every** prime $p\mid U$, choose the
width at the other primes so that $X$ wins strictly for all choices
at $p$. For each $p$, apply this to a target whose divisor changes
under $U/p$. Combine the other choices with that change by the
Chinese remainder theorem. The target wins at both widths, with
different divisors. The [prime shift criterion](lean/LeastPeriod.lean)
gives the result, including when some numerators coincide. The case
$r=0$ has only one candidate. Assume $r\ge1$ below.

## 1. Which comparisons need help?

Use the [cost lists](CORE.md) and number the offsets from 0 to $k$.
The horizontal and vertical costs total $H$ and $V$, with $H+V=r$.
The centre is $C=k^2+2V$. The corrections to $C-i^2$ are between
$-2r$ and $2r$. All candidates at this centre agree on

$$
I=[r+1,k-r-1].
$$

We leave out the two guard positions $r,k-r$, also shared, so a
different offset cannot be adjacent to $I$. There are $E=2r+2$
positions outside $I$. A hit at prime $q$ means $n\equiv x_i\bmod q$.
As in [the valuation formula](BAND.md#1-most-of-the-offsets-are-consecutive-squares-from-one-centre)
let $w_i$ be the valuation of $n-x_i$ capped at
$2\lfloor\log_q(2b)\rfloor$. The exponent in the divisor is

$$
\sum_i w_i-\max\bigl(w_0,\ \max_i(w_i+w_{i+1}-v_q(g_i))\bigr),
$$

where $g_i$ is the gap between consecutive distinct sizes. Each
entry costs $O(\log k)$ after multiplication by $\log q$. Below,
cost and gain always refer to natural logarithms. A positive gain
against $Y$ means a positive contribution to $\log(d_Y/d_X)$.

We use the following scales. Integer cutoffs can be rounded down.

| Scale | Purpose |
| :--- | :--- |
| $B=k^{0.48}$ | Ignore the first and last $B$ positions when estimating long stretches |
| $D=k^{0.489}$ | Separate close rivals from those with many missing offsets |
| $8r+10$ | Upper limit for unbiased random choices |
| $k^{0.52}<q\le k^{0.60}$ | Gain against rivals at the same centre |
| $k^{0.61}<q\le k^{0.98}$ | Gain against all other centres |

Reserve $p$ throughout. For each other prime up to $8r+10$, choose
the width uniformly modulo the capped prime power, independently.
We call these primes and $p$ the initial primes. Later sections
specify the other choices. We use the elementary prime estimates
[proved earlier](BAND.md#4-finding-enough-primes-for-every-offset),
in particular $\sum_{q\le x}(\log q)/q=\log x+O(1)$.

For a rival $Y$ at the same centre let $s$ be the number of its
offsets absent from $X$. This is also the number of missing offsets
in the other direction. The [reconstruction argument](BAND.md#1-most-of-the-offsets-are-consecutive-squares-from-one-centre)
gives $s\ge1$. Write $m$ for the number of indices with $x_i\ne y_i$.
A common offset can appear at different indices, so $m$ can exceed $s$.

### Alignment at different indices

The offset lists split into $O(1+\sqrt r)$ arcs of the form
$A-(i+t)^2$. Indeed, a horizontal cost creates a jump at its own
height, and a vertical cost changes the shift at its own boundary.
Cut at each such change using the [gap identity](CORE.md#lower-bound).
Each list has at most $\sqrt{2r}$ different positive costs of each
type. On a common subdivision two arcs either agree throughout
or meet at most once. Cutting out the equal positions thus still
leaves $O(1+\sqrt r)$ intervals.

Away from both ends by at least $B$, only costs of size at least
$B$ can create a cut. Here the count of intervals is
$O(1+r/B)=O(k^{0.03})$. At the bottom a changed offset cannot match
a different index in $X$, since consecutive uncorrected squares
there differ by more than $4r$. At the top a match between different
indices must have both indices below $r$. Discard at most $2B$
matches involving a top index below $B$ in either list. For each
pair of remaining upper arcs a displaced match solves

$$
i^2-j^2=c,\qquad 0<|c|\le 2r,
$$

since the upper corrections are constant on each arc. There are
$O(\sqrt r)$ solutions by factoring the difference of squares.
Consequently

$$
s\le m\le s+O(B+k^{0.06}\sqrt r)=s+o(D).
$$

This allows us to estimate the cost by changed indices and the
gain by genuinely new values.

## 2. The initial cost

Here are details of the probability bounds used below. For a sum of
independent variables with centred summands bounded in absolute value
by $M$ and total variance $W$, the error is at most

$$
O_A(\sqrt{W\log k}+M\log k)
$$

except with probability $O(k^{-A})$, for any fixed $A$. Indeed for
$|u|\le1$ use $e^u\le1+u+u^2$, multiply expectations and apply
Markov's inequality to the exponential, taking the parameter
$\min(1/M,\sqrt{A\log k/W})$ and using both signs. Constant sums
need no estimate. We take $A$ large enough for a union bound over
all possible individual arcs and subintervals. There are only
polynomially many, since the endpoints, shifts and constants are
integers bounded by $O(k^2)$.

For a square arc of length $L$ and a fixed prime $q$, the sum of
capped valuations times $\log q$ is at most

$$
O(L\log q/q+\log k).
$$

To see this, at level $a$ the roots of $z^2\equiv u\bmod q^a$
are covered by at most four progressions of step at least
$q^{\lceil a/2\rceil}$. For zero use divisibility by that step.
Otherwise the valuation of $u$ must be even, say $2e<a$.
Divide out $q^{2e}$ and lift the unit roots, giving step $q^{a-e}$.
Two unit roots have product of their difference and sum divisible
by the modulus. For odd primes this gives at most two roots,
and at 2 one of the sum and difference has valuation one, giving
at most four. Sum the resulting counts over the capped levels.

Thus $p$ and all primes up to $(\log k)^{10}$ together cost at most
$O(L\log\log k+\log^{11} k)$ on any arc, regardless of the choices.
For the remaining random initial primes use the two ranges separated
by $D$. In either range each entry has expected cost

$$
\sum_q\log q\sum_{a=1}^{2\lfloor\log_q(2b)\rfloor}q^{-a},
$$

independent of the offset. For the arc the largest summand is
$O((L/\log^{10} k+1)\log k)$. Bounding each variance by the
maximum times the expectation at that prime gives total variance

$$
O\big((L^2/\log^{10} k+L)\log^2 k\big).
$$

Use $\sum_{n>Z}n^{-2}=O(1/Z)$ for the first term and the prime sum
for the second. The simultaneous errors are therefore at most

$$
O(L/\log^3 k+\sqrt L\log^2 k+\log^2 k).
$$

In particular every individual offset has initial cost $O(\log^2 k)$
(use the fixed-prime bound directly for $p$ and apply the same
concentration estimate to **all** random primes for a singleton,
with maximum $O(\log k)$ and variance $O(\log^2 k)$).
Fix choices satisfying these estimates.

### Comparing the initial costs

For $s>D$ at a common centre use the changed indices only. Their
total length is $m=s+o(D)$ in each list. The number of arcs is
$O(1+\sqrt r)$. Summing the displayed error bounds costs
$o(s\log k)$, since the sum of the square roots of the lengths
is $O(\sqrt{m(1+\sqrt r)})$. The same is true for the small-prime
bound and the arbitrary prime $p$.

Through $D$ the expected sums cancel. Even paying the rival's full
omission at each prime costs only $O(\pi(D)\log k)=O(D)$.
Above $D$ charge only the target entries at changed indices, plus
the target omission weights. Indeed, use the rival's best omission
also in the target. The removed common entries cancel, and the
removed changed entries of the rival are covered by its own sum.
The weight charge across all primes is at most $\log\prod g_i$,
which is $O(\sqrt r\log k)$, since only $O(\sqrt r)$ gaps exceed one.
The expected charge per changed target entry above $D$ is at most

$$
\max(0,\log((8r+10)/D))+O(1)\le 0.021\log k+O(1).
$$

The initial cost **relative to this rival** is at most
$(0.021+o(1))s\log k$.

For a different centre use both full lists at all initial random
primes. Their expected sums cancel. The same bounds with length
$k+1$ and the omission charge $O((r+1)\log k)$ give total relative
cost $o(k\log k)$.

For $s\le D$ we need a bound sensitive to a few changes. The
[neighbourhood argument](BAND.md#2-the-price-of-beating-candidates-with-the-same-centre)
charges at most $3s$ fixed target entries plus the log of the lcm
of its weights. In fact there are $O(r^{1/3})$ **distinct** nonunit
weights. If there are $u$ of them, $\sum_i(i+1)(g_i-1)\le r$
is at least $\sum_{j=1}^u j(u+1-j)$ by pairing the smallest
indices with the largest excesses. Thus the initial relative cost
for a close rival is

$$
O(s\log^2 k+r^{1/3}\log k).
$$

## 3. Individual gains for close rivals

We use the [supply argument](BAND.md#4-finding-enough-primes-for-every-offset)
for each designated new offset $a$. For clarity, that argument
needs only $r\log k=o(k)$ for the endpoint errors, $r=o(k/\log k)$
for the exclusions, and $o(k/\log k)$ requested primes overall.
For each $a$ it forms

$$
\prod_{i=2r+2}^{k-2r-2}|i^2-(C-a)|.
$$

Its logarithm is at least $2k\log k-O(k)$. The contribution up to
$\eta k$ is at most $2k\log k+2k\log\eta+O(k)$ by the factorial
bound there. For sufficiently small fixed $\eta>0$ this leaves
$\gg k/\log k$ primes above $\eta k$, since each hits $O_\eta(1)$
indices. Exclude $p$ and primes hitting a target offset outside $I$
at width $a$. This costs $O(r+1)$ primes. The remaining choices give
at least one interior hit and no target boundary hit. Use width $a$
at the chosen prime. A rival containing $a$ must omit it and keep
the whole interior in any nonzero product. This gains at least
$\log q$ against it. No rival of the same centre gains against $X$,
since its omissions cannot save more of the shared interior than
the target's best omission. Each such prime costs $X$ at most
$O_\eta(\log k)$.

The important change is which offsets we designate. Fix a sufficiently
large constant $A$. Round all requested counts up.

**First difference from the interior.** If any bottom position differs,
take the smallest such index $i$. Its predecessor agrees with $X$.
The gap down to $y_i$ is $2i-1$ plus twice an integer between 0
and $r/(k-i+1)$. This gives $O(r\log(2r))$ possible values in total.
By the spacing at the bottom, $y_i$ is absent from $X$.

Otherwise take the largest differing upper index $i$, provided
$i\ge B$. Its successor agrees with $X$. The gap is $(2i+1)g_i^Y$,
with $g_i^Y\le 1+r/(i+1)$, again giving $O(r\log(2r))$ possible
values. We must check that $y_i$ has not landed on an earlier
$x_j$. If it has, $j<i$, $i-j\le 2r/i$, and

$$
(2i+1)g_i^Y
=\sum_{\ell=j}^i(2\ell+1)g_\ell^X
=(2i+1)G-2\sum_{\ell=j}^i(i-\ell)g_\ell^X,
\qquad G=\sum_{\ell=j}^i g_\ell^X.
$$

Here $j\ge i/2$ for large $k$, so $G\le2g_i^Y$.
The final subtracted term is positive and at most
$2(i-j)G=O((1+r/B)^2)=o(B)$. It cannot be a multiple of $2i+1$.
This proves that the selected value is new.

Give every possible value from these two rules $AD\log k$ primes.
For $s\le D$ this beats the entire initial cost whenever either rule
applies.

**Changes confined to the first $B$ positions.** There are only
$O(Br)$ possible new offsets here, by the correction bound. Allocate
$A\log k$ primes to each. This covers the term in $s$ and suffices
also for the weight charge if $s>r^{1/3}$.

For $s\le r^{1/3}$ give an additional $Ar^{1/3}$ primes to the
first new value from the top. At position 0 there are $O(r)$
possibilities. At a later position $i$ the preceding offset occurs
in $X$ at one of at most $1+\lfloor r^{1/3}\rfloor$ indices. Earlier
matches are in order and at most $s$ entries have been skipped.
The next gap has at most $1+r/i$ choices. This gives
$O(r^{4/3}\log(2r))$ designated values in total.

Thus the entire request is

$$
O_A\big(rD\log^2 k+Br\log k+r^{5/3}\log(2r)\big)=o(k/\log k).
$$

In particular $rD\le k^{0.999}$. Greedy assignment works. All these
primes eventually exceed $k^{0.98}$, so they are separate from the
two ranges still to come. Their total target cost is $o(k)$.

## 4. Many gains from long stretches

Now take $k^{0.52}<q\le k^{0.60}$, excluding $p$. Choose $n$
independently at each prime, uniformly among residues where $C-n$
is a nonzero square and there are no target hits outside $I$.
There are at least $(q-1)/2-E$ choices. Higher digits are arbitrary.

The target has two nonzero root classes of indices in $I$. Its
total valuation is at most $2k/q+O(1)$, since modulo $q^2>k$
there are at most two lifted indices and the cap is bounded in this
range. Thus its **entire** cost here is at most

$$
(0.16+o(1))k\log k.
$$

Take any rival at this centre. Let $S$ be the common valuation sum
in $I$, and $F\ge1$ the largest amount an omission can save there.
The target valuation is $S-F$. If the rival has $h$ new hits outside
$I$, an omission meeting $I$ leaves at least $S-F+h$ because the
guards have no hits. An omission outside $I$ leaves at least
$S+\max(0,h-2)$. In either case the gain in exponent is at least
$h/2$. This applies even to a hit of very high valuation. It also
shows that the close rivals cannot undo the preceding gains.

### Counting usable residues on an arc

We give the elementary estimate used here. For an odd prime $q$
and an interval of $L<q$ consecutive integers $z$, the number
for which $z^2+c$ is a nonzero square modulo $q$ is at least

$$
L/2-O(q^{3/4}\log q).
$$

If $c=0$ modulo $q$, at most one fails. Otherwise put
$u=y-z\ne0$ in $y^2-z^2=c$, so $z=(c/u-u)/2$.
For any nonzero frequency the sum over $u$ is of the form

$$
K(a,b)=\sum_{u\ne0} e^{2\pi\mathrm{i}(au+b/u)/q},
\qquad ab\ne0 \pmod q.
$$

All arithmetic inside the character is modulo $q$. By orthogonality,
the fourth moment over all $a,b$ is $q^2$ times the number of
ordered quadruples of nonzero elements with equal pair sums and
equal pair sums of reciprocals. For nonzero sum the product is also
determined, giving at most two orders for the second pair. For zero
sum there are $(q-1)^2$ quadruples. The fourth moment is therefore
at most $3q^4$. Scaling $u$ gives at least $q-1$ equal terms in the
moment for any fixed nonzero $a,b$, so $|K(a,b)|=O(q^{3/4})$.

Expand the interval indicator in additive characters. The absolute
sum of its normalised coefficients is $O(\log q)$ by the geometric
sum bound $O(1/\min(j,q-j))$ at frequency $j\ne0$. The constant
term contributes $(q-1)L/q$. Remove up to two solutions with $y=0$
and divide by two for the signs of $y$. This proves the estimate.

### Applying the count to every distant rival

Assume $s>D$. Take the differing positions, discarding the first
and last $B$ positions. Their $Y$ values form $O(k^{0.03})$ arcs
of total length $s+o(s)$ by section 1. They lie at the two ends,
so each length is at most $r<q$. On an arc $y_i=A-(i+t)^2$,
eligibility requires $(i+t)^2+C-A$ to be a nonzero square.
At each prime the estimate just proved counts at least

$$
s/2-o(s)
$$

eligible positions, uniformly. The combined error is
$O(k^{0.03+0.45}\log k)=o(D)$. We may discard the $o(s)$ displaced
common values too.

For a remaining $y$ the choice $n=y\bmod q$ is forbidden if it hits
one of the target's $E$ outside entries. For each such entry $x$,
the nonzero difference $y-x$ has size at most $2b$, so only $O(1)$
primes in this range divide it. The total loss in
$\sum_q(\log q)/q$ for this $y$ is $O(E\log k/k^{0.52})=o(1)$.
Every allowed hit has probability at least $2/q$. Thus the expected
sum of the hit weights $\log q$ on the retained arcs is at least

$$
(0.08-o(1))s\log k.
$$

There is one choice that achieves this lower bound, up to another
$o(s\log k)$, **for every such rival**. Apply section 2's concentration
estimate to each individual arc before deleting displaced values.
Such values can never be hit anyway. At most two indices hit per
prime on the arc, and any particular index hits with probability
$O(1/q)$. Thus the largest summand is $O(\log k)$ and the variance
is $O(L\log^2 k)$ for an arc of length $L$. The simultaneous errors
are $O((\sqrt L+1)\log^2 k)$ per arc, which sum to $o(s\log k)$.
This union bound only runs over polynomially many arcs.

The half-gain inequality now gives a gain of at least
$(0.04-o(1))s\log k$. This beats the initial cost
$(0.021+o(1))s\log k$. We have settled every comparison at the
target's centre.

## 5. Separating the centres

For $k^{0.61}<q\le k^{0.98}$ other than $p$, choose $n$ independently
and uniformly with $C-n$ a nonsquare, avoiding all outside target
offsets. This costs the target nothing. For every other centre $C'$
the difference $\Delta=C'-C$ is nonzero modulo $q$. At least
$(q-3)/4$ nonsquares $u$ have $u+\Delta$ a nonzero square. Indeed,
$y^2-x^2=\Delta$ has $q-1$ ordered solutions. At most two have
$x=0$, so at most $(q+1)/2$ values of $y$ have $y^2-\Delta$
square or zero. Remove $y=0$ and pair signs. Excluding up to $E$
residues still gives success probability at least $1/2-o(1)$ among
the allowed nonsquares.

For each $C'$ the sum of $(\log q)/q$ over its successful primes
has expectation at least $(0.185-o(1))\log k$ and variance
$O(k^{-0.61}\log^2 k)$. Chebyshev's inequality and a union bound
over at most $r$ other centres give simultaneous sums at least
$0.14\log k$. Every rival at such a centre has two classes of
interior hits at each successful prime. Even after two omissions
there remain at least $1.9k/q$ hits for sufficiently large $k$.
This gains at least $0.266k\log k$, beating the target's earlier
relative cost of at most $(0.16+o(1))k\log k$.

At every remaining prime through $2b$, except $p$, avoid all target
offsets. This is possible since $q>8r+10$ and the target occupies
at most $(q+1)/2+E$ residues. Larger primes do not affect the
divisors. The comparisons now hold strictly for every choice at
$p$, proving the stated result.

## Why the last part of the row is harder

At $r=k-2$ each centre group has three guaranteed positions. Its
neighbours share two of them with it. In section 4 we needed many
matches **inside a single interval shared across all groups**, after
allowing for the different centres. That interval can already be
empty halfway through the row. A long square arc in one candidate
can supply many hits, but a rival might have its arc at different
indices and with a different shift. Controlling those two changes
at once is the missing step in applying this method at the boundary.

## Verification and proof status

The [period checker](range_checks.py) recomputes the individual
periods using the [local calculation](divisor_periods.py). It checks
that their lcm agrees with the [saved data](losses-range.csv) and
that the numerator polynomials are distinct. For each prime divisor
$p$ of $U$, it verifies a change between $n$ and $n+U/p$ by the
[original column recurrence](period_checks.py), reducing each width
modulo the individual period. The last column gives each nonzero
choice as **p=n**. An unlisted prime uses zero. Floating-point
estimates helped to select some trial widths. The certificates and
their verification use only integer arithmetic.

For budgets 121 through 190 this covers 92,728 candidates and 3,775
shifts. In 3,683 comparisons the winning divisor itself changes.
The others witness a change of numerator at equal divisor. These
comparisons establish the full **formula** period. They leave open
whether the minimum divisor has a smaller period in some finite cases.

[TwoPositions.lean](lean/TwoPositions.lean) formalises the exact
two-position condition, the arithmetic obstruction to skipping a
short block, the positional cost comparison, and the half-gain
inequality given the two possible omission bounds.
[Exposure.lean](lean/Exposure.lean) formalises the implication from
simultaneous wins to the full minimum period. The asymptotic estimates
and the existence of the choices remain a written proof.

The [finite lemma checks](range_lemmas.py) test 5,956 ordered
same-centre comparisons at height 48 and surpluses 1 to 8. They
also test the half-gain bound on 1,300 positive comparisons.
These checks exercise the identities independently of the
large-height estimates.

~~~sh
python3 range_checks.py --jobs 4
python3 range_lemmas.py
python3 range_figure.py
cd lean
lake build
lake env leanchecker --fresh TwoPositions
~~~
