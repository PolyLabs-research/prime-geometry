# Can we distinguish two large raises and a large repeat?

Start with the staircase $21,20,\ldots,1$. It costs 231 twos.
With 21 more, raise the five largest sizes by one, then the
eleven largest by one. Spend the last five on an extra copy of
five. How can we tell this choice apart from the other 99 ways
to spend the same amount on two raises and one repeat?

**Two primes suffice in this example.** Choose a pair count $n$
with remainder 19 modulo 35. Keep a split if its divisor avoids
5. Nine survive. Testing 7 alone would leave 26. Only the split
$(5,11,5)$ survives both.

![All 100 positive splits at 252 twos. The star at raises 5 and 11 marks the only divisor divisible by neither 5 nor 7.](figures/double.svg)

One prime cannot do as well here. For any prime and any pair
count, keeping the splits whose divisors avoid that prime leaves
at least nine if it keeps this target. We checked every relevant
residue through 504. Divisibility depends only on the first digit,
since the divisor is a gcd of integer polynomials. Above twice
the budget every divisor is a unit by the [omission formula](BAND.md#1-most-of-the-offsets-are-consecutive-squares-from-one-centre).
This optimality concerns only tests for absence of a prime factor.

Does the split actually win? Take this pair count from the
[widths file](double-widths.txt).

~~~text
2320723323423534803333591786517719908334
~~~

| Comparison at this width | Candidates | Avoid both | Smallest divisor | Next smallest |
|---|---:|---:|---:|---:|
| Two raises and one repeat | 100 | 1 | 4,096 | 140,800 |
| All leading partitions | 35,002 | 1,179 | 4,096 | 16,384 |

The prime tests pick out one member of the first family. To show
it beats every leading partition we compared the full divisors.
[Lean](lean/DoubleExample.lean) checks the first row, including the
runner-up with raises 5 and 14. [Python](double_checks.py) checks
both rows and the limit on what one prime can do.

## The general claim

Write the budget as $m=k(k+1)/2+r$, where $0\le r\le k$.
A raise of size $a$ adds one to the largest $a$ distinct sizes.
A repeat of size $d$ adds a copy of part $d$. Every leading
partition has two [lists of costs](CORE.md), one for each operation.

Fix $0<\delta\le 1/3$. For all sufficiently large heights $k$,
choose **any** split

$$
1\le a\le b,\qquad a+b+d=r\le k,\qquad \min(a,d)\ge\delta k.
$$

The target $X$ with raises $[a,b]$ and repeats $[d]$ has strictly
smallest divisor among **all** leading candidates on an infinite
arithmetic progression of pair counts. It therefore gives the
unique longest wait for all sufficiently large counts on that
progression. The progression can depend on the split. The two
raises may be equal, or differ by just one. The surplus need not
fill the row.

We can leave any one prime $p\ge(\log k)^2$ free in the construction.
By the [period argument](DISPLACED.md#5-why-this-forces-period-factors)
the local period of this target at $p$ then divides the least
period of the minimum divisor.

This is a written argument awaiting independent review. It gives
no numerical threshold and uses many primes in general. The
[formal proof of the geometry](lean/DoubleRaise.lean) covers
the centre identities and identification results below.

## 1. Four square stretches and a missing clue

Put $K=k^2+2r$, $c=k-r$ and $t=k-d=a+b+c$. A square stretch
means that the offset at position $i$ equals a constant centre
minus the square of a consecutive index. The target has these
[canonical centres](DISPLACED.md#1-the-centre-remembers-the-shift).

| Positions | Centre | Square index | Length |
|---|---|---|---:|
| $0\le i<a$ | $A=K-2$ | $i$ | $a$ |
| $a\le i<b$ | $B=K-2a-1$ | $i$ | $b-a$ |
| $b\le i<t$ | $M=K-2(a+b)=k^2+2d$ | $i$ | $a+c$ |
| $t\le i<k$ | $D=(k+1)^2$ | $i+1$ | $d$ |

The last rule also gives the common terminal zero at $i=k$.
Exclude that position from the counts. Keep $B$ on the list
even when its stretch is empty.

Here is what a centre tells us about an arbitrary candidate $Y$.
Write $H,V$ for its total raise and repeat costs, $H+V=r$.
Before the first repeat becomes active, the defect of the
centre $E$ is

$$
K-E=2\sum_{h\le i}h + \#\{h>i\},
$$

counting raises with multiplicity. It never decreases in this
range. Once a repeat is active, the centre is at least $D$.
As in the [single-raise case](MIXED.md#which-rivals-can-use-these-rules),
$D$ occurs exactly for a singleton repeat list $[V]$ on the
last $V$ positions.

* Defect two means either two raises, both active, or the
  single raise $[1]$ after it has ended. Thus an $A$ stretch
  starts at zero or one.
* Seeing $A$ and $M$ rules out $[1]$. With two raises the even
  defect $2(a+b)>2$ requires both to have ended. Their sum is
  $a+b$, so $V=d$. Seeing $D$ as well gives repeats $[d]$.
* If $B$ also occurs, exactly one raise has ended there and
  it has size $a$. This identifies both raises. When $a=b$,
  seeing $A$ at position $a-1$ instead suffices. Both raises
  are then at least $a$ and their sum is $2a$.

So a rival that shares $A,M,D$ has only one moving parameter.
The difficulty is to make these observations favour the target
in the actual divisor comparison.

## 2. Why the second stretch cannot run late for free

Let $A',B',M',D'$ count positions with the four listed centres
in $Y$. Write $z=k-A'-B'-M'-D'$ for the other positions.

**End of the second stretch.** If $B$ occurs at or after $b$,
then $z\ge a$. To see this, let $j-1\ge b$ be its last position.
The defect $2a+1$ means that the active raises number $2s+1$
for some $s\ge0$, and the inactive ones sum to $a-s$. Therefore

$$
H\ge a-s+(2s+1)j\ge a+j.
$$

No repeat can be active before $k-V=H+c$. So $j<k$ and
the change at $j$ requires a raise of size $j$ to end.
The defect increases by at least $2j-1$, to at least
$2a+2j>2(a+b)$. It has skipped $M$. The entire interval
$[j,H+c)$ is unlisted, proving the bound. In particular, if
$z<a$ and $B'>0$, monotonicity gives $A'+B'\le b$.

### What the four centres should cost

Give $A,B,M,D$ prices $0,\kappa,3\kappa,2\kappa$ per position
respectively. Here $\kappa>0$ is a small constant depending only
on $\delta$. Give each unlisted position price $S/5$, where
$S\sim 0.04\log k$. Subtracting the target's price gives exactly

$$
\kappa F+(S/5-3\kappa)z,\qquad
F=(a-A')+2(b-A'-B')+(d-D').
$$

These choices make a late second stretch expensive, while giving
a positive comparison even against a rival with equal raises
and no second stretch. We will realise the prices to high accuracy
and make separate comparisons when an outer stretch is too long.

Set $\varepsilon=\delta/16$. The following cases cover all rivals.

1. For $z\ge\delta k/8$ the advantage is of order $k\log k$,
   since $F\ge-4k$.
2. If $A'>a+\varepsilon k$ or $D'>d+\varepsilon k$, reflected
   square indices will give an extra gain of at least $C_\delta k$
   in section 4. Choose $4\kappa<C_\delta/2$.
3. Otherwise suppose $z<\delta k/8$. We have
   $A'+B'\le b+\varepsilon k$ by the end bound if $B'>0$,
   and by the bound on $A'$ if $B'=0$. Thus
   $M'\ge a+c-2\varepsilon k-z>0$. If either $A'$ or $D'$
   vanishes, then $F\ge(\delta-3\varepsilon)k$.
4. The remaining rivals have $A,M,D$. Write their lists as
   $[u,v],[d]$, with $u\le v$, $u+v=a+b$ and $u\ne a$.
   Their intermediate centre $K-2u-1$ is unlisted, so
   $z=v-u$, including zero when the raises coincide. We get

$$
F=2z+u-a\ \ge\ N,\qquad N=z+|u-a|.
$$

For $u<a$ use $z=b-a+2(a-u)$. All changed positions are
in $[\min(a,u),\max(b,v))$, of length at most $2N$ and
contained in $[a-N,a+2N]$. The entire intermediate stretch
can change when $u$ moves by one. This is why we include its
length in $N$. We can localise the comparison to this interval.

## 3. Turning the prices into actual divisors

As in the [one-raise proof](MIXED.md#2-from-the-score-to-a-simultaneous-divisor-bound),
measure gain by $\log(d_Y(n)/d_X(n))$, with $d_X,d_Y$ denoting
divisors. At each prime $q\le 2m$ count the raw cost of an offset
$x$ as $\log q$ times the valuation of $n-x$ capped at
$2\lfloor\log_q(2m)\rfloor$. The omission formula subtracts
a saving of at most two adjacent costs, hence $O(\log k)$
per prime. When a single hit has a neighbouring gap of one
it can be omitted at no cost. Two nonadjacent hits always
leave at least one factor. Exclude the optional prime $p$
from every choice and sum below.

### Small primes and biased first digits

Fix the digits at $q\le Z=(\log k)^{10}$, for example all zero.
For each listed centre $R$ let $\alpha_R$ be the sum over these
primes and their capped levels $j$ of $\log q$ times the fraction
of residues $s\bmod q^j$ solving $s^2\equiv R-n$. By the
[square root counts](RANGE.md#2-the-initial-cost), the raw cost on
an arc of length $\ell$ is $\ell\alpha_R+O(\log^{11} k)$,
with $\alpha_R=O(\log\log k)$. At each level there are at most
four progressions of step at least $q^{\lceil j/2\rceil}$.

Take primes in the band $k^{0.04}<q\le k^{0.08}$ and write

$$
S=\sum_{\text{band}}\frac{\log q}{q}=0.04\log k+O(1),\qquad
\lambda_R=\frac15+\frac{\alpha_R-\mathrm{price}(R)}{S}.
$$

For large $k$ the four weights are positive with sum tending to
$4/5$. At each band prime choose the first digit of $n$
independently with probability

$$
\frac1q\left(1-\sum_{R\in\{A,B,M,D\}}\lambda_R\chi_q(R-n)\right),
$$

where $\chi_q$ is the quadratic character, zero at zero.
These probabilities sum to one and are positive.

For every possible centre $E$ the first-level cost per position
on complete blocks is

$$
W_E=\sum_{\text{band}}(1+\chi_q(E-n))\frac{\log q}{q}.
$$

The error on an interval from partial blocks is
$O(k^{0.08}\log k)$ since there are at most two roots per block.
The [quadratic correlation](MIXED.md#mean-cost-on-an-arc)
gives expectation $S-\lambda_E S+o(1)$ for listed $E$ and
$S+o(1)$ otherwise. Indeed the character cross sum is $q-1$
for equal centres modulo $q$ and $-1$ otherwise. For each
nonzero difference $E-R=O(k^2)$, the primes in the band dividing
it carry weight $O(k^{-0.04}\log k)$.

The variance of $W_E$ is $O(k^{-0.04}\log^2 k)$ and each
centred summand is $O(k^{-0.04}\log k)$. The
[independent sum bound](RANGE.md#2-the-initial-cost) and a
union bound over $O(k^2)$ integer centres give a single choice
with errors $o(1)$ simultaneously. Choose the second digit to
keep every listed $R-n$ nonzero modulo $q^2$. At most four digits
are forbidden. A unit has at most two roots at each higher level,
and valuation one has none. Thus higher levels cost the target
at most $O(\ell k^{-0.04}\log k+k^{0.08}\log k)$ per arc.
We can discard higher costs on the rival side.

Combining these estimates gives a baseline $4S/5$ plus the
specified price. This is a lower bound for unlisted centres,
where the small-prime cost was ignored. There are $O(\sqrt k)$
arcs per list, since $j$ distinct positive costs use at least
$j(j+1)/2$ units. The total error is $o(k)$, including the
omission savings at these primes. The common final zero cancels.

At the free prime the [single-arc bound](RANGE.md#2-the-initial-cost)
charges the target $O(\ell\log p/p+\log k)$ per arc if $p\le 2m$,
so the loss is $o(k)$ for every choice there. In case 4 cancel
the common raw costs outside the changed interval, keeping the
full allowance for omission savings. With a bounded number of
arcs the total error including the free prime becomes

$$
o(N)+O(k^{0.08}\log k+\log^{11} k).
$$

This is $o(N)$ when $N>k^{0.15}$. Closer rivals will need a
separate comparison.

## 4. Detecting an overlong outer stretch

We first record the character estimate used for the remaining
primes. For a nonconstant squarefree polynomial over an odd prime
field, the absolute complete quadratic character sum is at most
$(\deg f-1)\sqrt q$ by the
[Weil bound for multiplicative characters, Proposition 2.2](https://mathweb.ucsd.edu/~trshin/papers/polynomial_progressions_two_three.pdf#page=5).

At any unused prime $q>Z$ we can make all four $R-n$ nonsquares.
Merge coincident centres modulo $q$. Expanding the product of
$(1-\chi_q(R-n))/2$ for the $h$ distinct centres gives
$q/2^h+O(\sqrt q)$ choices after dropping zeros. Each nonempty
subset gives a squarefree product of linear factors. This avoids
every target offset, so these unused primes cannot hurt us.

In the next two intervals we need simultaneous nonsquares of the
form $s^2+e$ for three distinct nonzero residues $e$.
On any interval $I$ of at most $q$ consecutive integers the count is

$$
|I|/8+O(q^{3/4}).
$$

Indeed, expand the three indicators, excluding at most six zeros.
For each nonempty product $f$ of the quadratics, average its
character sum over shifts $1,\ldots,J$ with $J=\lfloor\sqrt q\rfloor$,
at boundary cost $O(J)$. By Cauchy–Schwarz, extending the
sum of squares to the whole field, the squared average is at most

$$
\frac{|I|}{J^2}\sum_{s\bmod q}
   \left|\sum_{h=1}^J\chi_q(f(s+h))\right|^2
\ll \frac{|I|}{J^2}(Jq+J^2\sqrt q).
$$

Each $f$ is squarefree of degree at most six. Two translates can
share a root for at most 36 differences of the shifts, accounting
for $O(J)$ exceptional pairs. Bound these trivially and use the
complete bound for every other pair. This proves the interval count.

### The reflected indices

Reserve the primes of section 5 first. Use the remaining primes
in the two intervals below, discarding $p$ and primes dividing
any difference of distinct listed centres. Each interval has
length at least $\delta k/2$ with endpoints between fixed positive
multiples of $k$. By the prime number theorem each contains
$\gg_\delta k/\log k$ primes uniformly in the split. We discard
only $O(k^{0.30})$ reserved primes and $O_\delta(1)$ others.
The intervals are disjoint since $a\le(k-d)/2$ and the second
interval lies above $k+1$ for large $k$.

**If the upper stretch is longer**, take

$$
5a/4\le q\le 7a/4.
$$

Choose $i\in[a,a+\varepsilon k/2]$ so that $i^2+R-A$ is a
nonsquare for each $R=B,M,D$. The interval count guarantees
a choice. Set $n=A-i^2$ locally. The target's only hit is at
$q-i$ on the first stretch. Indeed $a/4-\varepsilon k/2\le q-i
\le 3a/4$, and $a\le i<q$. The hit is internal, with gap one,
so the divisor avoids $q$. Every rival with $A'>a+\varepsilon k$
contains both $i$ and $q-i$ on its $A$ stretch, even in the
case starting at one. These positions are far enough apart
that its divisor keeps a factor $q$.

**If the lower stretch is longer**, take

$$
k+t-3\delta k/4\le q\le k+t-\delta k/4.
$$

Choose $j\in[t-\varepsilon k/2,t]$ so that $j^2+R-D$ is a
nonsquare for $R=A,B,M$. Set $n=D-j^2$ locally. The lower
square indices in the target run from $t+1$ to $k+1$ and

$$
k-3\delta k/4\le q-j\le k-\delta k/4+\varepsilon k/2.
$$

Thus $q-j$ is the only target hit, well inside the run since
$d\ge\delta k$. It too can be omitted freely. A rival with
$D'>d+\varepsilon k$ starts at square index $k-D'+1\le j$.
Its hits at $j$ and $q-j$ are again nonadjacent.

Neither construction causes any loss to the target. Each gives
at least $C_\delta k$ in log gain against all rivals with the
corresponding excess, for some fixed $C_\delta>0$. This supplies
the constant used to choose $\kappa$.

## 5. When the raises almost coincide

We still have to separate case 4 when $N\le k^{0.15}$. For
each such $u$ choose one offset $y$ of the rival missing from
the target, writing $x_i$ for the target offsets.

* For $u>a$, the rival still uses $A$ at $a$. Take $y=A-a^2$.
  Here $b>a$, so $x_{a-1}>y>x_a$.
* For $u<a$, the rival uses $K-2u-1$ at $u$ since $v>u$.
  Take $y=A-(u+1)^2+2$. Then $x_u>y>x_{u+1}$.

We need the following comparisons to be harmless even for
rivals with $N$ as large as $\sqrt k$. For all these rivals
the changed interval lies within distance $2\sqrt k$ of $a$.
Set aside the positions within $5\sqrt k$ of either $a$ or $b$.
Outside this set every such rival shares the target offsets
and their neighbours, with gaps one.

### Finding enough primes

For each chosen $y$ take the first $\ell=\lfloor\delta k/2\rfloor$
positions on the $A$ stretch. These are outside the set we
put aside. The [prime supply estimate](CENTRES.md#supply)
gives $\gg_\delta k/\log k$ primes $q>\eta k$ dividing

$$
\prod_{i=0}^{\ell-1}|y-x_i|
$$

for a sufficiently small fixed $\eta>0$. Indeed the log product
is at least $2\ell\log k-O_\delta(k)$ since the square indices
in $y$ are within $O(k^{0.15})$ of $a$. Counting square roots at
each power of an odd prime bounds the valuation by
$2\ell/(q-1)+O(\log k/\log q)$. Two costs $O(k)$ in log weight.
The primes through $\eta k$ therefore account for at most
$2\ell\log(\eta k)+O_\delta(k)$, with the error constant uniform
for small fixed $\eta$ at large $k$. Choose $\eta$ to leave at
least $k$ in log weight. Each larger prime contributes
$O_\eta(\log k)$.

Discard $p$ and every prime dividing $y-x_i$ at a position put
aside. These distances are nonzero and $O(k^2)$, giving only
$O_\eta(\sqrt k)$ exclusions for each $y$. There are
$O(k^{0.15})$ possible $u$ since $|u-a|\le N$. Thus we can
allocate $\lceil k^{0.15}\rceil$ distinct primes to each,
without reuse, before choosing the reflected indices.

### What each reserved prime does

Set $n=y$ modulo the capped power of its assigned prime.
We can compute the valuation at the formal width $y$ itself.
The target has a hit on the first stretch. Every target hit
is outside the positions put aside. Every rival of case 4
with $N\le\sqrt k$ shares these hits and can save no more
of their weight than the target can, since the target gaps
there are one.

The rival that contains $y$ has a zero factor at the formal
width. Every nonzero omission product must omit it. Its position
is separated from all shared hits, so these products retain
all their weight. The target can save at least one hit.
Thus each assigned prime gains at least $\log q$ against that
rival and loses nothing against the others with $N\le\sqrt k$.

Against arbitrary rivals the worst loss over all reserved primes
is $O_\delta(k^{0.30}\log k)=o(\sqrt k)$. Each prime exceeds
$\eta k$ so each target stretch has only $O_\eta(1)$ hits.

## 6. Combining the comparisons

Choose $\delta$, then $\varepsilon$ and the reflected prime
intervals, then $\kappa$, and finally take $k$ sufficiently large.
All estimates are uniform over the stated splits.

* In cases 1 to 3 the gain is at least a positive constant times
  $k$ after the reflected primes. The errors and possible loss
  at reserved primes are $o(k)$.
* In case 4 for $N>\sqrt k$, the margin $\kappa N$ covers the
  local errors and the entire possible loss at reserved primes.
  For $k^{0.15}<N\le\sqrt k$ the local errors are still $o(N)$
  and the reserved primes cause no loss.
* For $N\le k^{0.15}$ the reserved gain is
  $\gg k^{0.15}\log k$, more than the local error in section 3.

All comparisons are strict. The Chinese remainder theorem
combines the chosen digits through $2m$. The estimates hold
regardless of the free prime's digits. Fixing those as well
gives a progression with constant divisors. The largest leading
coefficient belongs uniquely to $X$, so eventually its wait
is longest on the progression.

## 7. What we checked

At each of six end-of-row budgets we tested every positive split
into two unordered raises and a repeat, including small costs.
Each split gets its own pair count. Every one wins strictly.

| Height | Twos | Splits | Leading candidates at this budget |
|---:|---:|---:|---:|
| 19 | 209 | 81 | 17,490 |
| 20 | 230 | 90 | 24,842 |
| 21 | 252 | 100 | 35,002 |
| 22 | 275 | 110 | 49,010 |
| 23 | 299 | 121 | 68,150 |
| 24 | 324 | 132 | 94,235 |

A search using local valuations found the [634 widths](double-widths.txt).
Each line gives height, smaller raise, larger raise, repeat and
pair count. The [replay](double_checks.py) uses integer arithmetic
to verify **33,228,306** strict comparisons. It also verifies the
[actual-win inequalities](ALL-WINNERS.md#reading-the-evidence) at
each supplied width, so the result persists on adding any
nonnegative multiple of the combined divisor period.

For speed, replace each factor in a prefix of the offset list by
its gcd with a fixed positive integer. Take the gcd of all prefix
products with one adjacent pair removed. This divides the original
divisor since each full omission removes at most an adjacent pair
from the prefix. Extending by one entry either keeps that entry
or removes the last pair, giving the short recurrence in the
checker. Only a bound strictly above the target divisor ends a
comparison early. Otherwise we calculate the rival divisor directly.

The replay separately checks the geometry, the bound on the end of
the second stretch and the score inequalities on 141,572 comparisons
through height 12. The finite examples give no starting height for
the written argument and leave open what happens when a cost stays
bounded as the height grows.

~~~sh
python3 double_checks.py --example
python3 double_checks.py --jobs 4
python3 double_figure.py
cd lean
lake build
lake env leanchecker --fresh DoubleRaise
lake env leanchecker --fresh DoubleExample
~~~

The [next investigation](PAIRED.md) adds a second repeat. Both
pairs can be equal, so two stretches can disappear at once.
