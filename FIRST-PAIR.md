# Can one pair of intervals detect the whole error?

Start with a square $N=m^2$. Look at the primes between one fifth and
one third of that square. Split them at one quarter. **Add the logarithm
of each prime on the left twice, then subtract each logarithm on the
right once.** How far can this total wander from $N/60$?

[Lean proves](analytic/FirstIntervals.lean) that the following assertion
is **equivalent to the Riemann hypothesis (RH)**. There is one constant
$C\ge 0$ such that for every integer $m\ge 2$,

$$
\boxed{\left|
2\sum_{N/5<p\le N/4}\log p -
\sum_{N/4<p\le N/3}\log p - \frac{N}{60}
\right|\le C m(\log m)^2,\qquad N=m^2.}
$$

Both sums run over primes. The logarithms are natural. We have proved
the equivalence and a cancellation result across smaller copies of the
intervals. **An independent proof of the displayed inequality remains open.**

![At 144 the first interval contains 29 and 31. The second contains 37, 41, 43 and 47. The weighted total is about −1.333.](figures/first-intervals.svg)

At $m=12$ the total is $\log((29\cdot31)^2/(37\cdot41\cdot43\cdot47))$.
The reference value $144/60=2.4$ comes from the interval lengths.
The left interval is $N/20$ long and the right interval is $N/12$
long, so twice the first length minus the second is $N/60$.

## What changed in the first pair?

The [previous investigation](DYADIC-MOMENTS.md) kept the first 173 pairs
at $m=16{,}384$. We asked whether the **first** comparison alone could
control the full error. The answer depends on the weights.

Write $a=\lfloor N/5\rfloor$, $b=\lfloor N/4\rfloor$ and
$c=\lfloor N/3\rfloor$. For an error sequence $f$ put
$L=f(b)-f(a)$ and $R=f(c)-f(b)$. The two readings are

$$
D_f(N)=L-R=2f(b)-f(a)-f(c),\qquad
W_f(N)=2L-R=3f(b)-2f(a)-f(c).
$$

* With **equal weights**, we found an error that the comparison misses.
  A strictly increasing curve with bounded steps and limiting slope
  three can have bounded $D_f(N)$ at every height while its error grows
  beyond the RH scale. This is a statement about general curves.
  Whether the original first pair achieves the proposed $O(m\log m)$
  estimate for the actual primes remains open here.
* With **double weight on the left**, the one comparison $W_f(m^2)$
  recovers the full square-root log-squared bound for every curve
  satisfying the growth and step conditions below. We use the full
  allowance $m\log^2 m$ because we only need one reading at each square.

[Lean verifies the separation](analytic/FirstSeparation.lean) on the
same curve. The new theorem gives a different route to RH. It does
not imply the stronger second moment estimate on the original pairs.

## Why can we recover the whole error?

Write $w(n)=\sqrt n\log^2 n$. Assume $|f(n)|\le Bn$ and
$|f(n+1)-f(n)|\le K(1+\log(n+1))$ for constants $B,K$. These
hypotheses allow much larger errors than $w$.

**1. Centre the pair at any integer.** The proposed estimate on
$W_f(m^2)$ extends to $W_f(N)=O(w(N))$. Between consecutive squares
there are only $O(\sqrt N)$ steps. Each endpoint advances at most one
place per step, so the total cost is $O(\sqrt N\log N)$.
[The sampling proof](analytic/FirstSample.lean) also shows that we can
restrict to $N=4n$. This gives

$$
H_f(n)=3f(n)-2f(\lfloor4n/5\rfloor)-f(\lfloor4n/3\rfloor).
$$

**2. Check the cost of both endpoints.** Let $u=\lfloor4n/5\rfloor$ and
$v=\lfloor4n/3\rfloor$. The coefficient on the centre is three.
The [two bounds](analytic/FirstWeights.lean) we need are

$$
2u+v\le(3-1/20)n,\qquad
2w(u)+w(v)\le(3-1/100)w(n)
$$

with the first valid for all $n$ and the second valid for sufficiently
large $n$. The first follows from $2(4/5)+4/3=44/15<3$. For the
second, the limiting coefficient is $2\sqrt{4/5}+\sqrt{4/3}\approx
2.944$. Lean uses rational inequalities once $\log n\ge20$.

**3. Improve the bound at every height together.** One endpoint is
larger than the centre, so ordinary induction on height would need
an estimate it has yet to prove. Instead, if $|H_f(n)|\le Cw(n)$,
choose $M\ge100C$ large enough to cover the finite initial range.
Starting with the linear bound, [induct on the number of substitutions](analytic/FirstInverse.lean).
For every $t\ge0$ and all $n\ge2$,

$$
|f(n)|\le M w(n)+(59/60)^t Bn .
$$

Indeed, insert the preceding bound into
$3|f(n)|\le |H_f(n)|+2|f(u)|+|f(v)|$. The gap of $1/100$ covers
$Cw(n)$. The remaining linear coefficient shrinks by a factor of at
most $59/60$. At fixed $n$, letting $t$ grow removes it entirely.
The reverse direction is the triangle inequality with the same weights.

## How does this give an RH criterion?

Let $\theta(k)=\sum_{p\le k}\log p$. [The first-pair theorem](analytic/FirstPair.lean)
applies to each of the following errors.

| Error sequence $f(k)$ | Connection to RH |
|---|---|
| $\theta(k)-k$ | Higher prime powers contribute $O(\sqrt k)$. [Lean transfers](analytic/FirstTheta.lean) the criterion for Chebyshev's $\psi$ to $\theta$. |
| $\theta(k)+\theta(2k)-3k$ | The two prime sums used in the earlier work. [Halving](analytic/Dyadic.lean) recovers the one-scale estimate. |
| $\log R_k-3k$ | $R_k$ is the [LCM of the nonadjacent square differences](STAIRCASE-RH.md). Its logarithmic jump is at most $2\log(2k)$ for $k\ge2$. |

For each sequence the full bound $f(k)=O(w(k))$ is equivalent to RH.
The proof uses the [conditional analytic implications](analytic/README.md#analytic-inputs-and-scope)
in the existing Lean package.

For the first sequence the difference between the expression inside
the box and $W_f(m^2)$ is $3b-2a-c-N/60$. The square residues give
the [sharp bounds](analytic/FirstIntervals.lean)

$$
-\frac34\le 3b-2a-c-\frac{N}{60}\le\frac{29}{15}.
$$

The lower endpoint occurs at $m=15$ and the upper at $m=8$.
The bounded correction changes only the constant in the criterion.

## What can equal weights miss?

Consider the complex power $x^z=x^\sigma e^{it\log x}$, with
$z=\sigma+it$. Its size grows as $x^\sigma$ while its direction
rotates. At the three unrounded endpoints, divide by the centre
value $(N/4)^z$ for $N>0$. The endpoints then have values
$u=(4/5)^z$ and $v=(4/3)^z$. The equal-weight comparison vanishes
at **every** positive scale if $u+v=2$.

![The endpoint vectors u and v add to 2. After doubling the first weight, 2u plus v misses 3 by about 0.289.](figures/first-wave.svg)

[Lean proves that such a $z$ exists](analytic/FirstRoot.lean) with
$1/2<\sigma<1$. The illustration uses $z\approx0.578084+195.843818i$.
The proof requires no floating-point estimate of a root.

Here is the construction. For $\sigma$ between $1/2$ and 1, form a
triangle with sides $A=(4/5)^\sigma$, $B=(4/3)^\sigma$ and base 2.
The triangle exists because $AB=(16/15)^\sigma>1$ implies $A+B>2$,
and each side $A,B$ is less than 2. Let $\alpha,\beta$ be the angles
between the base and sides $A,B$ respectively. We want the first
endpoint to have argument $\alpha$ and the second to have argument
$-\beta$, modulo a full turn. Seven turns in one direction and nine in
the other give two formulas for the required frequency,

$$
t=\frac{14\pi-\alpha}{\log(5/4)}
 =\frac{18\pi-\beta}{\log(4/3)} .
$$

[The angle proof](analytic/FirstAngles.lean) bounds cosines, logarithms
and $\pi$ by rational numbers. After clearing the positive denominators,
the difference is positive at $1/2$ and negative at 1. Continuity gives
an exact match. This is a root of the **comparison equation**. It carries
no claim about a zero of the Riemann zeta function.

Three checks turn the picture into an obstruction.

1. **Integer endpoints.** Above 1 the derivative has magnitude
   $|z|x^{\sigma-1}\le |z|$. [Rounding all the endpoints](analytic/FirstWave.lean)
   costs at most $4\max(1,|z|)$, even when an endpoint rounds to zero.
2. **Real errors.** At least one of the real and imaginary coordinates
   exceeds the target scale in the sense that it is not $O(w(n))$.
   Otherwise their combined magnitude $n^\sigma$ would also be $O(w(n))$.
3. **Increasing curves.** [Rescale that coordinate](analytic/FirstObstruction.lean)
   to make its steps at most one in magnitude. The resulting $f$ is
   sublinear and $3n+f(n)$ is strictly increasing. All equal-weight
   readings remain bounded. Yet $W_f(m^2)$ fails the square-height
   bound, by the recovery theorem.

The example rules out a deduction using only the limiting slope,
monotonicity, bounded steps and the equal-weight reading. An argument
using further arithmetic properties of the actual primes remains possible.

## What cancels without assuming RH?

There is a genuine cancellation result for the original first pair.
For a reading $g$ define its alternating sum over reciprocal scales by

$$
\mathcal A_N(g)=\sum_{d=1}^N(-1)^{d-1}g(\lfloor N/d\rfloor).
$$

[Lean verifies](analytic/FirstDilation.lean) the following bounds for
both $g=D_f$ and $g=W_f$ at every square $N=m^2$.

| Input error $f$ | Bound on the alternating sum |
|---|---|
| $\theta(k)-k$ | $O(m)$ |
| $\theta(k)+\theta(2k)-3k$ | $O(m\log m)$ |

The reason is that the floor maps commute. For example,
$\lfloor\lfloor N/d\rfloor/5\rfloor=\lfloor\lfloor N/5\rfloor/d\rfloor$.
Since the errors vanish at zero, the alternating sum of the comparisons
equals the comparison of the three alternating sums.

For the one-scale prime error, the [factorial identity](analytic/AlternatingPsi.lean)
gives the main term $N\log 2$ for the alternating sum of $\psi$.
[The integer quotients](analytic/AlternatingLinear.lean) have the same
main term. [The total weight of higher powers](analytic/FirstAltTheta.lean)
bounds their alternating contribution because their cumulative sum is
nondecreasing. For the second scale, replacing twice a floor by the
floor of twice the argument can lose one row. Its logarithmic cost
gives the extra factor of $\log m$.

**Can the smaller copies isolate the first term?**
[The overlap argument](INTERVAL-OVERLAP.md) combines the alternating
sums at three heights. The answer for $W_f$ with $f(k)=\theta(k)-k$
is yes, up to $O(m)$ error, using only rows at or below $m^2/12$.
We can also let the minimum number of overlaps grow with $m$ at
a cost of $O(m\log^2m)$. An independent bound for the remaining
signed sum would recover the boxed criterion and remains open.

## Finite checks

[The integer scan](first_scan.cpp) covers all $2\le m\le16{,}384$.
For the boxed expression the unique maximum of the absolute error
divided by $m\log^2m$ occurs at **$m=4$**, within
$[0.244054067,0.244054145]$. Here the left interval is empty and the
right contains only 5. Restricting to $1024\le m\le16{,}384$ gives a
maximum within $[0.021934251,0.021934285]$ at $m=1029$.

To compare the two readings on the scale of the earlier block question,
the table uses the same denominator **$m\log m$** for both. The entries
are rounded maxima over $4\le m\le16{,}384$, the range where the first
block exists. They use the centred errors with the exact floor lengths.

| Source | Equal weights | At $m$ | Double left weight | At $m$ |
|---|---:|---:|---:|---:|
| Staircase | 0.349208 | 5 | 0.499352 | 5 |
| Two prime sums | 0.275441 | 22 | 0.540568 | 6 |
| Single prime sum | 0.290241 | 4 | 0.470578 | 4 |

The weighted reading can be larger on this sample. Its advantage lies
in the proof that it recovers the full error. The [enclosures](first-pair.csv)
give finite evidence only. They are independent of the Lean proofs.

## Reproduce the results

[Build and audit the formal proofs](analytic/README.md). For the scan
and the drawings, use Python 3.10 or later and GCC with 128-bit integer
support. The full scan takes about 1.1 GiB of memory.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv first_scan.cpp -o /tmp/first-scan
/tmp/first-scan > /tmp/first-pair.csv
python3 first_checks.py /tmp/first-pair.csv
python3 first_figure.py
```

The scans share the [integer enclosures](scan_prefix.hpp) described in
[the block experiment](DYADIC-MOMENTS.md#reproduce-the-results).
[The checker](first_checks.py) verifies coverage, restores the rounding
correction for the boxed test, and checks that each maximum is separated
from every other entry in its range. It compares both readings with
direct computations through $m=32$ and independent floating-point
sums through $m=2048$. The [drawing code](first_figure.py) approximates
the frequency solely to place the arrows.
