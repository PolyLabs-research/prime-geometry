# How close is the staircase to a straight line?

**The main research goal is to bound staircase growth directly from the geometry.**
The Lean proofs here show exactly what such a bound would imply.

Start with the squares $0,1,4,9,16$. Subtract any two whose positions
are at least two apart. The six answers are $4,8,9,12,15,16$. Their
least common multiple is $720$. Add the square $25$ and the answer
jumps to $25{,}200$. Can we predict the size of these jumps, or at least
how much they add up to?

Write $k$ for the largest index and put

$$
R_k=\operatorname{lcm}\{i^2-j^2 : 0\le j,\ j+2\le i\le k\}.
$$

This is the [square-difference formula for a triangular budget](PERIODS.md#a-direct-rule-for-triangular-budgets).
We study its natural logarithm so that a multiplication becomes an addition.
The predicted line is $3k$. To compare errors across heights, define

$$
A(k)=\frac{|\log R_k-3k|}{\sqrt{k}(\log k)^2},\qquad k\ge2.
$$

![The normalized error is 1.410 at height four, 0.840 at five and 0.772 at six. The chart shows all heights from four to twenty-five.](figures/staircase-error.svg)

## What Lean proves

**Each of the following statements is equivalent to the Riemann hypothesis (RH).**

* [Unit bound](analytic/StairSharp.lean). For every integer $k\ge5$, $A(k)<1$.
* [Height-five record](analytic/StairSharp.lean). Every integer $k>5$ satisfies $A(k)<A(5)$.
* [Square heights](analytic/StaircaseAnalysis.lean). For every integer $m\ge3$, $A(m^2)<1$.
* [Asymptotic bound](analytic/StairCriterion.lean). There is a constant $C$ with $A(k)\le C$ for all sufficiently large $k$.

The first cutoff is sharp. Height four fails the inequality unconditionally.
More precisely, for **any** starting height $N$, the unit bound holds at
every $k\ge N$ if and only if $N\ge5$ and RH holds.

| Height $k$ | Budget $k(k+1)/2$ | $R_k$ | $A(k)$, rounded |
|---:|---:|---:|---:|
| 4 | 10 | 720 | 1.410322 |
| 5 | 15 | 25,200 | 0.840011 |
| 6 | 21 | 151,200 | 0.772350 |
| 7 | 28 | 11,642,400 | 0.472119 |
| 8 | 36 | 302,702,400 | 0.365627 |
| 9 | 45 | 908,107,200 | 0.440030 |

The rise from eight to nine illustrates why monotone decay of the ratio
would be too strong a conjecture. The **LCM itself** is monotone, which
is enough to justify the square-height test.

## How prime powers enter

Let $L(n)=\operatorname{lcm}(1,\ldots,n)$. Chebyshev's function
$\psi(n)$ is the sum of $\log p$ over all prime powers $p^a\le n$
with $a\ge1$. Thus $\psi(n)=\log L(n)$.

Every permitted difference factors as $(i-j)(i+j)$. The two sides have lengths
at most $k$ and $2k$. Hence $R_k$ divides $L(k)L(2k)$. At $k\ge3$
the distinct prime divisors of $R_k$ are exactly the primes through
$2k-3$. For $p\le k$ we can use the square $p^2$. For $k<p\le2k-3$,
the indices $(p+3)/2$ and $(p-3)/2$ give the product $3p$.
Conversely $i+j\le2k-2$ and a prime above $k$ must be odd.

The [balanced-power proof](analytic/StairBalanced.lean) controls multiplicities.
For every prime $p$ and $t\ge1$,

$$
\begin{aligned}
p^{2t}\mid R_k &\iff p^t\le k,\\
p^{2t+1}\mid R_k &\iff (p+1)p^t\le 2k.
\end{aligned}
$$

For example, an odd exponent can be attained with sides $p^t$ and
$p^{t+1}$. These have the same parity, including when $p=2$. Any less
balanced allocation costs at least as much total length.

### The missing factors

Let $D_k=L(k)L(2k)/R_k$. We have the exact identity

$$
\log R_k+\log D_k=\psi(k)+\psi(2k).
$$

For $k\ge2$ every prime in $D_k$ occurs just once. If $p\le k$,
let $t$ be the greatest exponent with $p^t\le k$. The prime contributes
to $D_k$ exactly when

$$
p^{t+1}\le 2k < (p+1)p^t .
$$

At any given $t$, there is room for at most one such prime. Two
candidates $p<q$ would give $(p+1)p^t\le q^{t+1}\le2k$.
For $p>k$ only $2k-1$ can contribute. At $k=4$ the missing primes
are $2$ and $7$, and $12\cdot840=720\cdot14$.

There are at most $1+\lfloor\log_2 k\rfloor$ missing factors, all at
most $2k$. Taking logarithms gives the [unconditional estimate](analytic/StairError.lean)

$$
0\le\psi(k)+\psi(2k)-\log R_k\le6(\log k)^2 \qquad(k\ge2).
$$

This bounds the discrepancy between the two descriptions of the staircase.
The much harder question concerns the discrepancy from $3k$.

## Why the implication runs both ways

Put $f(n)=\psi(n)-n$. The identity gives

$$
\log R_k-3k=f(k)+f(2k)-\log D_k .
$$

If $f$ has the square-root times log-squared bound, so does the left
side. In reverse, a bound on the staircase controls the sum
$f(k)+f(2k)$. To recover $f(n)$, halve $n$ and subtract $f(\lfloor n/2\rfloor)$.
For odd $n$ the extra step costs at most $\log n+1$ because the jump
of $\psi$ is the von Mangoldt function. At each halving the weight
is at most three quarters of its previous value once the smaller
argument is at least two. This makes the accumulated errors a geometric sum.
[Dyadic.lean](analytic/Dyadic.lean) proves the induction.

For real $x$, $\psi(x)=\psi(\lfloor x\rfloor)$, so the centring term
changes by less than one. [VonKoch.lean](analytic/VonKoch.lean) connects
the resulting estimate to Mathlib's formulation of RH. It uses the
[Lean formalisation of Schoenfeld's bound](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/7c447f133be3fe12fde0f6129565858d851da0a2),
including the analytic converse from [rh-prime-error](https://github.com/AIOvernight/rh-prime-error).
The converse takes a bound as input. No unconditional RH theorem is invoked.

## How we fix the constants

* [Direct arithmetic](analytic/StairSmall.lean) gives $4/5<A(5)<1$
  together with the [lower bound at five](analytic/StairLarge.lean).
  It gives $A(k)<4/5$ for $6\le k\le73$. The finite comparisons use
  integer inequalities, bounding logarithms by comparing twelfth powers
  with powers of two.
* [Assuming RH](analytic/StairLarge.lean), Schoenfeld's estimate applies
  to both $k$ and $2k$ for $k\ge74$. Their summed errors cost less
  than $3/8$ of the weight, and the correction costs at most $3/8$.
  Thus $A(k)<3/4$ there.
* Conversely, either the unit bound or the height-five record gives
  a fixed bound on a tail, which suffices for the analytic converse.

## The next geometric target

It suffices to prove directly, for every integer $m\ge3$,

$$
\boxed{|\log R_{m^2}-3m^2|<4m(\log m)^2.}
$$

Indeed, for $m^2\le k<(m+1)^2$, the two neighbouring square heights
bound $R_k$ from either side. The line $3k$ moves only $3(2m+1)$ over
that interval. [Interpolation in Lean](analytic/StairSquares.lean) shows
that even an unspecified fixed multiple of $m(\log m)^2$ on square
heights suffices.

One concrete approach is to track the new factors in each strip of
$2m+1$ rows. Write the signed change as

$$
B_m=\log\!\left(R_{(m+1)^2}/R_{m^2}\right)-3(2m+1).
$$

Summing $B_m$ from $m=3$ to $M-1$ gives exactly the error at $M^2$
minus the error at $9$. The open task for this approach is to bound those
**signed sums** without using RH or an equivalent prime-counting estimate.
The existing geometric reading theorems distinguish partitions. They give
no bound yet on this accumulation.

The [investigation of strip cancellation](STRIP-PAIRS.md) rules out
immediate compensation, proves a bound for two sums of rows, and reduces
the remaining problem to the signed differences of neighbouring intervals.
[Grouping those pairs by powers of two](DYADIC-MOMENTS.md) gives a
shorter signed criterion and a bound on the total contribution of
higher prime powers. [The first-pair theorem](FIRST-PAIR.md) then
gives a separate criterion using a single comparison per square height
by doubling the weight of the lower interval.

## Scope and reproduction

The formal criterion starts at the [square-difference LCM](lean/Staircase.lean).
The proof that this equals the shortest eventual formula period of the
walk for **all** triangular budgets remains a [written argument](PERIODS.md).
[PeriodCheck.lean](lean/PeriodCheck.lean) proves minimality at budgets six
and ten. The criterion does not depend on extending that formalisation.

[Build and audit the Lean proofs](analytic/README.md) · [Replay the integer checks](staircase_checks.py) · [Regenerate the plot](staircase_figure.py)

This is an equivalence. A direct geometric proof of the bound remains
open in this project. We make no priority claim for this formulation.
