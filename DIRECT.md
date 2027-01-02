# Can we bound the surviving comparison directly?

Take the [one surviving width](NEST-CONVERSE.md) at height $m^2$. Count
the logarithms of primes once through $V$ and twice on $(V,y]$. How
close is the result to the weighted length $2y-V$?

**We can bound the contribution of complete blocks of the lattice.**
After we remove them, the largest prime power that appears explicitly
in the remaining sum is at most $m/(\log m)^{5/2}$ for all sufficiently
large $m$. Its coefficient still depends on a large region of the
lattice. We need cancellation between these weighted counts and a
specific area term. The [Lean proof](analytic/DirectCriterion.lean)
shows that this remaining bound is equivalent to RH. It remains open.

[![Two short runs of distinct endpoints in a block of 546 levels, with a central band in which the endpoints coincide.](figures/direct-levels.svg)](DIRECT-LEVELS.md)

There is a reason to work on just one endpoint first. In each large
[block of levels](DIRECT-LEVELS.md), the proportion with $y=V$ tends
to about **77.15%**. A [paper argument](DIRECT-WINDOW.md) shows why a
uniform bound even on the shaded bands of an unbounded sequence of
blocks would suffice.

## Which comparison?

Write $\theta(n)=\sum_{p\le n}\log p$ over primes and $E(n)=\theta(n)-n$.
The [comparison theorem](analytic/NestSharp.lean) asks for a constant
independent of $m$ such that at all sufficiently large heights

$$
|2E(y)-E(V)|\ll W,\qquad W=m\sqrt{\log m}.
$$

This is the allowance for the selected comparison. The earlier
[sum over all classes](CLASS.md) has a different scale.

For reference, let $L=1+\lfloor\log m\rfloor$, $Q=15L$, $K=5L-1$,
$R=\lfloor\min(K^3,\sqrt{Km})/Q\rfloor$. Let $d_0,e$ be the first
two [surviving indices](analytic/FrontInterval.lean) after $R$. Write
$P$ for the power of two strictly between $Q$ and $2Q$, and $I$ for
the largest power of two at most $R$. Take $p=P$ if $4Q<3P$ and
$p=3P/2$ otherwise. Then

$$
A=Qe,\quad u=pI,\quad b=\min(u,A),\qquad
V=\lfloor m^2/A\rfloor,\quad y=\lfloor m^2/b\rfloor.
$$

Eventually $b\ge(\log m)^3$ and $b\asymp A\asymp(\log m)^3$.
In particular $W\asymp\sqrt y(\log y)^2$.

## Complete blocks cost at most a logarithm each

Use $\psi(x)=\sum_{j\le x}\Lambda(j)$, where $\Lambda(p^a)=\log p$
for $a\ge1$ and $\Lambda$ is zero elsewhere. Let $\gamma$ denote
Euler's constant. For positive integers $k\le n$ set

$$
F_n(k)=\psi(\lfloor n/k\rfloor)-n/k+1+\gamma.
$$

Keep the **real** quotient in the subtraction. Fix $d\ge1$ and
follow the multiples $k=dj$ up to $n$. With $q=\lfloor n/d\rfloor$
and $H_q=\sum_{j=1}^q1/j$, the whole block is

$$
B(n,d)=\sum_{j=1}^{q} F_n(dj)
       =\log(q!)-\frac nd H_q+(1+\gamma)q. \tag{1}
$$

Indeed each prime power $r$ occurs $\lfloor q/r\rfloor$ times.
Grouping the lattice points $jr\le q$ by product gives the sum of
$\log i$ through $q$, using $\sum_{r\mid i}\Lambda(r)=\log i$.
See [the factorial identity](analytic/AlternatingPsi.lean) and
[the exact block](analytic/DirectQuot.lean).

Why add $1+\gamma$? At integer arguments put
$G(q)=\log(q!)-qH_q+(1+\gamma)q$. Then $G(1)=\gamma$ and

$$
G(q+1)-G(q)=\log(q+1)-H_q+\gamma.
$$

Since $\log q+\gamma\le H_q\le\log(q+1)+\gamma$, each increment
lies between zero and $\log(1+1/q)$. Adding the increments gives
$0\le G(q)\le\log q+\gamma\le H_q$. Across the rest of the cell
we subtract the fractional part of $n/d$ times $H_q$. Thus

$$
|B(n,d)|\le H_q\le1+\log n \qquad(n\ge1).
$$

The empty cell has value zero. This [block estimate](analytic/DirectHarm.lean)
uses no assumption on the distribution of primes.

## Remove the blocks and turn the lattice around

Let $\mu$ be the Möbius function. For any integer cutoff $D\ge1$ put

$$
c_D(k)=\sum_{\substack{d\mid k\\ d\le D}}\mu(d),\qquad
T(n,D)=\sum_{D<k\le n}c_D(k)F_n(k).
$$

The coefficient is one at $k=1$ and zero for $2\le k\le D$.
[Grouping by product](analytic/DirectInvert.lean) gives the exact identity

$$
F_n(1)+T(n,D)=\sum_{d=1}^D\mu(d)B(n,d). \tag{2}
$$

Use (2) twice at $y$ and once with a minus sign at $V$. Since
$\psi(n)-\theta(n)=O(\sqrt n)$, [Lean proves](analytic/DirectQuot.lean)
for all $1\le V\le y$ and $D\ge1$, with an absolute constant $C$,

$$
|2E(y)-E(V)+2T(y,D)-T(V,D)|
\le 3D(1+\log y)+C\sqrt y+2. \tag{3}
$$

Choose $D=\lceil m/\sqrt{\log m}\rceil$. The right side of (3)
is $O(W)$ unconditionally. Consequently the precise remaining target is

$$
\boxed{|2T(y,D)-T(V,D)|\ll W.} \tag{4}
$$

To see which prime powers can still contribute, set
$J(n)=\lfloor n/(D+1)\rfloor$ and $C_D(t)=\sum_{D<k\le t}c_D(k)$.
Sum first over $k$ in the region $jk\le n$, $k>D$. We get

$$
T(n,D)=\sum_{j=1}^{J(n)}\Lambda(j)C_D(\lfloor n/j\rfloor)
       -\mathcal A_D(n),\qquad
\mathcal A_D(n)=\sum_{D<k\le n}c_D(k)(n/k-1-\gamma). \tag{5}
$$

Both $J(V)$ and $J(y)$ are eventually at most $m/(\log m)^{5/2}$
by the bound on $b$ and the choice of $D$. The proof covers the
[range and cost](analytic/DirectBound.lean), the [exchange of sums
and the equivalence of (4) to RH](analytic/DirectCriterion.lean).

The integer weights in (5) still require arithmetic information.
For computation, grouping by divisors as in (2) gives, for $t,n\ge1$,

$$
C_D(t)=\sum_{d\le D}\mu(d)\lfloor t/d\rfloor-1,\qquad
\mathcal A_D(n)=n\left(\sum_{d\le D}\frac{\mu(d)}d H_{\lfloor n/d\rfloor}-1\right)
-(1+\gamma)C_D(n).
$$

The two subtractions of one remove $k=1$. Set $C_D(0)=0$.

## Why taking magnitudes too soon fails

Here is a paper obstruction. Extend $F_n(k)$ by zero for $k>n$.
For any prime $k$ in $(0.9y,y]$ and large $m$, we have $k>D$,
$c_D(k)=1$ and $F_y(k)=1+\gamma-y/k$ because $\psi(1)=0$.
If $k>V$ then $2F_y(k)-F_V(k)=2F_y(k)>1/4$. If $k\le V$, then

$$
2F_y(k)-F_V(k)=1+\gamma-(2y-V)/k
\ge 1+\gamma-(2y-k)/k>3/2-11/9>1/4.
$$

The [prime number theorem](https://dlmf.nist.gov/27.2#E3) gives
$\asymp y/\log y$ primes here. Hence summing the absolute values of
the individual $k$ terms after combining the endpoints already costs
more than any fixed multiple of $W$. This lower bound applies only
to that absolute sum. The signs in (4) and the subtraction in (5)
are essential to the question.

## A numerical check

The first two heights reuse the [nested scans](NEST.md). The third
has $L=20$, $R=443$, $d_0=444$, $e=445$, $u=131072$ and $A=133500$.
These finite examples all precede the eventual cubic cutoff.

| $m$ | $y$ | $V$ | $J(y)$ | $2E(y)-E(V)$ | $2T(y,D)-T(V,D)$ |
|---:|---:|---:|---:|---:|---:|
| 69,694,507 | 59,591,759,366 | 59,591,759,366 | 3,633 | −228,829.130 | −22,571.527 |
| 87,931,248 | 84,515,542,163 | 84,515,542,163 | 4,110 | −288,640.834 | −23,071.216 |
| 178,490,000 | 243,062,439,727 | 238,641,798,501 | 5,935 | −327,779.377 | −203,792.069 |

For the largest $y$, the weighted prime-power sum in (5) is about
$-44{,}600{,}588.179$ and the area about $-44{,}443{,}812.005$.
Their difference is about $-156{,}776.174$. Although the last possible
row is 5,935, the calculation still uses Möbius values through
$D=40{,}948{,}368$. The two endpoints here have $J(V)=5827$ and
$J(y)=5935$. Their two tail values have the same sign.

[The scan](direct_scan.cpp) computes $\theta$ independently by
removing composites from log factorial sums. It evaluates (2) and
(5) with long doubles and checks the residual in (2) at each
endpoint. All four [saved residuals](direct-scan.csv) have magnitude
below $0.000002$. A separate [segmented sieve](nest_scan.cpp)
confirms all four prime counts and provides [fixed-point enclosures
for the prime errors](direct-endpoints.csv) in billionths. The
floating-point results are numerical checks. Only the sieve uses
directed bounds for those errors.

Reproduce from the root with Python 3, GCC and OpenMP. The last
command checks the scan, verifies the selected denominators, checks
six complete blocks of levels and draws the figure.

```sh
g++ -std=c++17 -O3 -Wall -Wextra direct_scan.cpp -o /tmp/direct-scan
/tmp/direct-scan > /tmp/direct-scan.csv
g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp nest_scan.cpp -o /tmp/nest-scan
/tmp/nest-scan --selected > /tmp/direct-endpoints.csv
cmp /tmp/direct-endpoints.csv direct-endpoints.csv
python3 direct_checks.py /tmp/direct-scan.csv
```

## The remaining geometric question

On the [single-endpoint bands](DIRECT-LEVELS.md), (4) reduces to
$|T(V,D)|\ll W$. Can the discrepancy in (5) be bounded by grouping
neighbouring rows **before** taking absolute values? A successful
estimate must account for the cumulative weights $C_D$ and the area
together. The finite checks give examples of that cancellation.
They supply no uniform estimate as the height grows.

[The follow-up](ROWS.md) accounts for the area with two complete
families of multiples. It identifies the limitation of short groups
and gives a signed criterion over odd prime powers.
