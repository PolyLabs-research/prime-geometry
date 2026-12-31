# Could the three shorter periods be the only ones?

At nine twos, two candidates need a factor of seven that the winning
formula can do without. At 26 and 27 the lost factor is three.
[The first survey](LOSSES.md) found no other cases up to 105.
The [extension](losses-extension.csv) finds none from 106 to 120.

Can this keep happening arbitrarily far out? The following argument
rules it out in a growing interval at the start of each sufficiently
large triangular row. **The question for the whole row remains open.**

**Follow-up.** The [new argument](RANGE.md) reuses the supply
of primes from section 4. It treats long stretches of different
offsets together and widens the interval to $r\le k^{0.51}$ for
sufficiently large $k$.

## A growing interval with no exceptions

Write the budget uniquely as

$$
b=T_k+r,\qquad T_k=\frac{k(k+1)}2,\qquad 0\le r\le k.
$$

A row of the [survey diagram](figures/losses.svg) starts at $T_k$.
The [first column](PERIODS.md) has one leading partition and the
[second](LOSSES.md#one-above-a-triangular-budget) has two. We now
allow the number of leading partitions to grow with $k$.

**Theorem (written proof).** There are constants $c>0$ and $k_0$ such
that for $k\ge k_0$ and

$$
0\le r\le c\,\frac{\sqrt{k}}{\log k},
$$

the shortest eventual period of the winning formula equals the
combined period of all the leading candidates. Even the smallest
divisor alone has this full period.

In particular, there can be only finitely many exceptions at any
fixed distance $r$ above a triangular number. The proof gives no
practical starting value of $k_0$. The survey through 120 is an
independent finite result.

### What has to be shown

As in [the formula proof](PERIODS.md#what-repeats), take just the
partitions of $b$ with $k$ distinct sizes. Candidate $X$ supplies a
monic degree-$k$ polynomial and a periodic positive divisor $d_X(n)$
at width $n$. Eventually the smallest divisor wins, with coefficient
order breaking ties. Write $U$ for the least common multiple of the
individual divisor periods. We work with their periodic extensions.
The leading coefficient of a winning formula is the reciprocal of
the winning divisor.

We will prove a stronger assertion. **Fix any candidate $X$ and any
prime $p$ dividing $U$. We can choose the width at all the other
primes so that $X$ has strictly smallest divisor for every choice at
$p$.** Choices at a prime mean residue classes modulo sufficiently
high powers of that prime. The Chinese remainder theorem combines
the finitely many choices.

For each $p\mid U$, some candidate's divisor changes under the shift
$U/p$. Its $p$-part must change, because every other prime part has
period a prime power dividing $U/p$. Take this candidate as $X$ and
keep the changing residue at $p$. The other choices are unchanged
in their effect by this shift. Thus $X$ wins on both sides with
different divisors. By [the prime shift test](lean/LeastPeriod.lean)
the minimum has full period. [Exposure.lean](lean/Exposure.lean)
formalises this last implication. It also works with repeated
numerators.

We prove the stronger assertion along every sequence with $k\to\infty$
and $r=o(\sqrt{k}/\log k)$. This suffices for the stated constants.
Otherwise, for each $j$ take a failure with $k\ge j$ and
$r\log k/\sqrt{k}\le1/j$. The resulting sequence contradicts the
assertion. We can assume $r\ge1$ since $r=0$ is immediate.

### One local comparison at 107 twos

With $107=T_{14}+2$, compare the partition starting $16+13+12$
with the one starting $15+14+12$. Both continue down to one.
The divisor comes from a list of offsets. Each product in its gcd
omits the first offset or two adjacent offsets. If an offset agrees
with the width modulo 19, keeping it puts 19 into the product.

![The first candidate can skip its only matching offset. The second candidate has two matches four positions apart.](figures/band.svg)

The width 199 stands for an entire residue class. The two
nonadjacent matches in the second list cost it a factor of 19.
Our construction uses many such choices at different primes.
The challenge is to help one target against every rival at once.

## 1. Most of the offsets are consecutive squares from one centre

List the distinct sizes as $\lambda_i=k-i+\alpha_i$ for
$0\le i<k$ in decreasing order and put $\lambda_k=0$. The
$\alpha_i$ are nonnegative and nonincreasing. Let $e_j$ count
copies of size $j$ beyond the first. Then

$$
H=\sum_i\alpha_i,\qquad V=\sum_j j e_j,\qquad H+V=r.
$$

Thus $\alpha_i=0$ for $i\ge r$ and $e_j=0$ for $j>r$. Assume
$k>4r+4$ throughout. Put $C=k^2+2V$ and call it the centre.

The [product formula](QUASI.md#the-largest-divisor-needed) uses the
strictly decreasing offsets $x_i=2\sum_a\min(a,\lambda_i)-\lambda_i$,
where $a$ ranges over all parts with repetitions. Substitution gives

$$
\begin{aligned}
x_i&=k^2+2r-i^2+(2i-1)\alpha_i-2\sum_{h<i}\alpha_h &&(0\le i<r),\\
x_i&=C-i^2 &&(r\le i\le k-r),\\
x_{k-j}&=2kj-j^2+2\sum_\ell e_\ell\min(\ell,j) &&(0\le j<r).
\end{aligned}
$$

Reserve the interior indices $I=\{r+1,\ldots,k-r-1\}$. There are
$E=2r+2$ offsets outside $I$. The two extra boundary indices
$r,k-r$ ensure that a genuinely different offset of a candidate with
the same centre has no neighbour in $I$ in that candidate's list.

For a fixed centre, the offset set determines the candidate.
The first offset gives $\lambda_0=2b-x_0$. Successive upper differences
are $(2i+1)(\lambda_i-\lambda_{i+1})$ for $0\le i<r$, determining
the sizes. At the bottom, the step from $j-1$ to $j$ is
$2k-2j+1+2\sum_{\ell\ge j}e_\ell$ for $1\le j\le r$.
These steps recover all repetition counts.

Write $g_i=\lambda_i-\lambda_{i+1}$. With $h_i=n-x_i$, the divisor
is the gcd of the product omitting $h_0$ and the products omitting
$h_i,h_{i+1}$ with weight $g_i$. For a prime $q$ let $w_i$ be
$v_q(h_i)$ capped at $2\lfloor\log_q(2b)\rfloor$. The
[capping argument](QUASI.md#a-common-period-for-all-partitions)
gives

$$
v_q(d_X)=\sum_i w_i-
\max\left(w_0,\ \max_{0\le i<k}(w_i+w_{i+1}-v_q(g_i))\right).
$$

We use $[d]_q=q^{v_q(d)}$. Each capped entry costs at most
$2\log(2b)=O(\log k)$ in logarithms. For every prime and width,

$$
\log[d_X]_q\le 2k+O((r+1)\log k).
$$

Indeed, except for the largest valuation in $I$, the interior
valuations sum to at most $v_q((2k)!)$. For a maximising index $i$,
each other valuation is bounded by $v_q(|i^2-j^2|)$. The product
of all these distances over $0\le j\le k$, $j\ne i$, divides
$(2k)!$ as in the [two-candidate proof](LOSSES.md#the-cost-of-the-changing-prime).
Use $v_q((2k)!)\le2k/(q-1)$ and $\log q\le q-1$.
The remaining $E+1$ entries are capped.

## 2. The price of beating candidates with the same centre

Keep $p$ arbitrary, and also set aside 2. At all other primes
$q\le 2E+1$ choose a width where every entry of $X$ in $I$ is a unit.
We can do this using a list of only $O(\log k)$ integer widths,
each in $[0,2b]$ and distinct from all offsets of $X$.

To see this, sample uniformly from this interval with the offsets
removed. For each such odd $q$, the probability that $C-n$ is a
nonsquare modulo $q$ is at least $1/4$ for large $k$. Before removing
the offsets the proportion is $(q-1)/(2q)+O(q/b)$, and removing
$k+1$ values changes it by $O(k/b)$. A list of
$\lceil 12\log k\rceil$ independent samples misses some prime with
probability at most $(2E+1)(3/4)^{\lceil12\log k\rceil}<1$.
Choose a suitable entry from this same list separately at each prime.

Call these small primes together with $2,p$ the initial primes.
For each individual offset $x$ of $X$, its total capped logarithmic
cost over them is $O(\log^2 k)$. For a single sampled width the
contribution from all primes using it is bounded by $\log|n-x|$.
The two unrestricted primes each cost $O(\log k)$. Consequently the
total cost of $X$ at the initial primes is at most $4k+o(k)$,
using the bound in section 1 at $2,p$ and the absence of interior
hits at the others.

For a rival $Y$ with the same centre, let $s$ be the number of offsets
of $X$ absent from $Y$, also the number in $Y$ absent from $X$.
We have $s\ge1$. We claim the following sharper bound at the initial
primes, with an absolute implied constant.

$$
\sum_q\log\frac{[d_X]_q}{[d_Y]_q}
\le O(s\log^2 k+\sqrt r\log k).
$$

At a single prime, cancel common entries from the two sums in the
valuation formula. The omission in $Y$ may remove up to two entries.
Any removed entry belonging only to $Y$ is paid for by its own
contribution to the sum. A single remaining common entry can also
be omitted in $X$. Two common neighbours in $Y$ can be omitted
together in $X$ unless separated there by a run of entries missing
from $Y$. In that case charge both endpoints of that run as well.
Thus the cost is bounded by the valuations at at most $3s$ fixed
positions of $X$ (missing entries and their neighbours), plus
$\max_i v_q(g_i)$ for the possible weight of an omission in $X$.

The total weight charge is at most $\log\prod_i g_i$.
Since $\sum_i(i+1)(g_i-1)=H\le r$, at most $\sqrt{2r}$ gaps
exceed one, all bounded by $r+1$. This proves the claim.

## 3. How many different offsets must we favour?

For each rival $Y$ of the same centre we want to make its divisor
large compared with $X$ by choosing some widths equal to offsets
of $Y$ absent from $X$. We allocate primes to **offsets**, so a
single choice can help against many rivals.

There are $O(r^2)$ possible such offsets $a$ altogether. At each
of the $2r$ end positions the variable part has range $O(r)$ by
the formulas in section 1, using $(i+1)\alpha_i\le r$.

For rivals with $s\le\sqrt r$, designate one of their new offsets
as follows. If any occur at the top, take the first from the top.
Otherwise take the first from the bottom. There are only
$O(r^{3/2}\log(2r))$ possible designated values.

* At the very top there are at most $r+1$ choices. At a subsequent
  top position $i$ the preceding offset belongs to $X$. All preceding
  offsets form a subsequence of $X$, skipping at most $s$ entries,
  so that predecessor has at most $1+\lfloor\sqrt r\rfloor$ possible
  positions in $X$. Subtract $(2i-1)g_{i-1}$, with
  $1\le g_{i-1}\le 1+r/i$ for the rival.
* Counting from zero at the bottom, the same argument applies to the
  preceding offset at step $j$. The variable part of the step is
  twice an integer between zero and $r/j$.

Summing these counts gives the claimed bound. Let $A$ be a sufficiently
large absolute constant. Give each possible new offset
$\lceil A\log k\rceil$ primes and each designated value an additional
$\lceil A\sqrt r\rceil$ primes. We need at most

$$
O_A(r^2\log k)=o(k/\log k)
$$

distinct primes. We will choose them larger than $\eta k$ for a
sufficiently small **fixed** $\eta>0$. For large $k$ each such prime
has logarithm at least $(\log k)/2$.

## 4. Finding enough primes for every offset

We record elementary estimates to keep the constants uniform. Write
$\pi(x)$ for the prime count. The estimates needed are

$$
\pi(x)=O(x/\log x),\qquad
\sum_{q\le x}\frac{\log q}{q-1}=\log x+O(1),
$$

where all sums over $q$ in this proof are over primes. For the first,
the primes in $(m,2m]$ divide $\binom{2m}{m}\le4^m$.
Summing over dyadic intervals gives $\sum_{q\le x}\log q=O(x)$.
Splitting at $\sqrt x$ proves the count bound. For the second, put
$N=\lfloor x\rfloor$. Summing $\lfloor N/q^a\rfloor$ over powers shows

$$
\log(N!)=N\sum_{q\le N}\frac{\log q}{q-1}+O(\pi(N)\log N).
$$

The rounding errors and omitted geometric tail cost $O(\log N)$
per prime. Use $\log(N!)=N\log N+O(N)$ by integral comparison.
Replacing $q-1$ by $q$ in the estimate changes it by $O(1)$.

Fix a possible new offset $a$ and put $t=C-a$. For an upper
offset $t\le r^2$, by the upper formula and $H+V=r$.
For a lower offset $t\ge(k-r)^2$ by the lower formula. Consider

$$
P_a=\prod_{i=2r+2}^{k-2r-2}|i^2-t|.
$$

Every factor is a nonzero distance from $a$ to an interior offset
of $X$. It is at least $\min(i,k-i)^2/4$ in this interval and at
most $2b$. Thus $\log P_a\ge 2k\log k-O(k)$, since removing
$O(r)$ endpoints costs $O(r\log k)=o(k)$.

As in section 1, separate a maximising index for each prime.
All the other valuations sum to at most $v_q((2k)!)$. Hence

$$
\begin{aligned}
\sum_{q\le\eta k}v_q(P_a)\log q
&\le 2k\sum_{q\le\eta k}\frac{\log q}{q-1}
       +\pi(\eta k)\log(2b)\\
&\le 2k\log k+2k\log\eta+O(k).
\end{aligned}
$$

The implied constant is independent of the fixed $0<\eta<1/8$
once $k$ is sufficiently large in terms of $\eta$.
Choose $\eta$ small enough that the remaining primes contribute
at least $k$ to $\log P_a$. We may decrease it further in section 5.

For $q>\eta k$ the congruence $i^2\equiv t\pmod q$ has at most
two roots modulo $q$. Thus only $O_\eta(1)$ factors are divisible by
$q$, each contributing at most $\log(2b)$. At least
$\Omega_\eta(k/\log k)$ distinct primes are available for **each**
$a$. Exclude $p$ and all primes dividing $a-x$ for any of the $E$
offsets $x$ of $X$ outside $I$. This removes only $O(E)$ primes,
since $0<|a-x|\le 2b$. We can now choose the allocations of section 3
greedily, with no prime used twice. The total number requested is
smaller than the supply for every single offset.

### What each choice buys

For a prime allocated to $a$, use the local width $n=a$.
The only hits in $X$ are interior. At least one occurs because
$q\mid P_a$. Let $S$ be the sum of their valuations and $D$ the
largest adjacent sum inside $I$. We have $D\ge1$.
Interior gaps are one, so $v_q(d_X)=S-D$. For every rival of the
same centre, the same interior factors occur. No omission can
remove more than $D$ of their valuation, so its divisor valuation
is at least $S-D$.

If the rival contains $a$, a nonzero product in its gcd must omit
the zero factor at $a$. By the boundary indices reserved in section 1,
this omission leaves every interior entry in place. Its divisor
valuation is at least $S$. Thus every prime assigned to $a$ improves
the ratio against every rival containing $a$ by at least $q$,
and never worsens it against a rival of the same centre.

The $s$ new offsets of $Y$ together supply at least
$(A/2)s\log^2 k$ in logarithmic advantage. If $s\le\sqrt r$, the
designated value supplies at least $(A/2)\sqrt r\log k$ more. For
$s>\sqrt r$ the first term alone covers both costs in section 2.
Taking $A$ large makes all comparisons strict.

These primes cost $X$ only $o(k)$ in total. At each such prime
only $O_\eta(1)$ interior entries are hit. Their logarithmic cost
is $O_\eta(\log k)$, and we allocated $o(k/\log k)$ primes.

## 5. Beating all the other centres at once

Consider the primes $\eta k<q\le k/8$ still unused, excluding $p$.
By section 4 we can fix $\eta$ so small that for large $k$

$$
W=\sum_q\frac{\log q}{q}\ge 256.
$$

Indeed the sum before the exclusions is $\log(1/(8\eta))+O(1)$.
The excluded primes cost $o(1)$ in this sum. We also have
$W=O_\eta(1)$.

Independently at each of these primes choose a uniform width residue
avoiding **all** offsets of $X$. The interior offsets occupy at most
$(q+1)/2$ residues and $E=o(q)$. Thus such choices exist and give
$[d_X]_q=1$.

For a different centre $C'$, the difference $\Delta=C'-C$ is
nonzero modulo $q$ since $0<|\Delta|\le2r<q$. With probability
at least $1/8$, $C'-n$ is a nonzero square modulo $q$. To prove it,
count values $u=C-n$ that are nonsquares with $u+\Delta$ a nonzero
square. The equation $y^2-x^2=\Delta$ has $q-1$ solutions by choosing
the nonzero factor $y-x$. At most two have $x=0$. Consequently at
least $(q-1)/2$ values of $y$ have $y^2-\Delta$ nonsquare. Remove
$y=0$ and pair the two signs. This leaves at least $(q-3)/4$
values of $u$. Removing the $E$ possible outside offsets still
leaves at least $q/8$ good residues.

For each centre $C'$ let $Z_{C'}$ sum $(\log q)/q$ on its good
primes. Then

$$
\mathbb E Z_{C'}\ge W/8,\qquad
\operatorname{Var}(Z_{C'})\le W\max_q\frac{\log q}{q}
=O_\eta(\log k/k).
$$

By Chebyshev's inequality the probability that $Z_{C'}<W/16$
is $O_\eta(\log k/k)$. There are at most $r$ other centres, so
the union bound tends to zero. One set of choices works for all.

On each good prime every rival at that centre has at least
$\lfloor |I|/q\rfloor$ interior hits. Even after two omissions its
valuation is at least $k/(2q)$ for large $k$, since $q\le k/8$
and $|I|=k-o(k)$. Its logarithmic advantage in divisor size over
$X$ at these primes is at least $kW/32\ge8k$.
This exceeds the entire possible cost of $X$ at the earlier primes,
$4k+o(k)$. Rivals of the same centre cannot gain anything against
$X$ here.

At every remaining prime $q\le2b$ choose any residue avoiding the
offsets of $X$. We have $q>2E+1$, so $(q+1)/2+E<q$.
Larger primes do not occur in any divisor. All choices can now be
combined. The comparisons hold strictly for every residue at $p$.
This proves the theorem.

## What is still missing?

The estimate that runs out first is the supply of distinct primes
in section 4. We have a guarantee of order $k/\log k$ available
for each offset, and our construction can request order $r^2\log k$
in total. For $r$ comparable to $k$ even the common interior used
in this proof need not exist. The interval proved here covers a
vanishing fraction of a long row. It gives no reason to treat 120
as a final cutoff.

The [exact geometric boundary](CORE.md) is now known. After measuring
from each candidate's own centre, all candidates share precisely
the indices $r$ through $k-r$. The last shared position disappears
when $2r>k$. This pinpoints where the common interval ends. The
estimates used here also require enough primes for each comparison,
so the period theorem still has the narrower range stated above.

This is a written research argument awaiting independent review.
Only the final implication from witnesses to minimality is formalised
in [Exposure.lean](lean/Exposure.lean). The [new finite checks](extension_checks.py)
test the offset identities on 496 shapes, check 4,496 same-centre
comparisons and replay 603 failed shifts using the original column
recurrence.
The [earlier checks](loss_checks.py) cover 2,193 more. In both files
a saved pair **p=r** gives the residue for the shift by the listed
period divided by $p$. Missing entries use residue zero.

~~~sh
python3 loss_checks.py
python3 extension_checks.py
python3 band_figure.py
python3 periods.py 106 107 108 --check
cd lean
lake build
lake env leanchecker --fresh Exposure
~~~
