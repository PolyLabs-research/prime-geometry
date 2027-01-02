# Can neighbouring prime-power rows supply the cancellation?

At the largest [test endpoint](DIRECT.md#a-numerical-check), a sum of
about $-44.6$ million nearly matches an area of about $-44.4$ million.
Could we divide the area among the rows, pair up neighbours and prove
that the remaining errors are small?

**Pairing cannot give the required bound on the sum of magnitudes.**
But we can account for the area with just two families of multiples.
After that, we can also remove all even rows and the first few odd ones.
[Lean proves](analytic/RowCriterion.lean) that the remaining **signed**
estimate is equivalent to the Riemann hypothesis. Proving the estimate
is still open.

![In the largest single-endpoint calculation the corrections reduce the area to 737. Pairing saves 496 out of 5,984,557 in the sum of magnitudes.](figures/row-cancellation.svg)

Here each row has an integer index $j$. It carries weight $\Lambda(j)$,
which equals $\log p$ at $j=p^a$ with $a\ge1$ and zero elsewhere.
Thus consecutive rows include empty positions. Pairing adjacent
**nonempty** rows would be a different procedure.

## The remaining test

Use the [selected endpoints](DIRECT.md#which-comparison) $V\le y$
at height $m^2$ and write

$$
L=1+\lfloor\log m\rfloor,\quad D=\left\lceil m/\sqrt{\log m}\right\rceil,
\quad h=D+1,\quad J(n)=\lfloor n/h\rfloor,\quad W=m\sqrt{\log m}.
$$

The same corrected weight $C^*$, defined below, works at both endpoints.
It vanishes for $0\le t<h$. Put

$$
R(n)=\sum_{\substack{L<j\le J(n)\\j\ \mathrm{odd}}}
  \Lambda(j) C^*(n/j).
$$

The theorem `row_odd_iff_RH` says that

$$
\boxed{\quad |2R(y)-R(V)|=O(W)\quad\Longleftrightarrow\quad\mathrm{RH}.\quad}
$$

The constant must work for every sufficiently large integer $m$.
There is no separate area term in this test. All remaining prime powers
satisfy $L<j\le m/(\log m)^{5/2}$ eventually. The coefficients still
use Möbius values through $D$.

## Why two families of multiples?

Recall the [exact sum](DIRECT.md#remove-the-blocks-and-turn-the-lattice-around)

$$
T(n,D)=\sum_{j=1}^{J(n)}\Lambda(j) C_D(\lfloor n/j\rfloor)-\mathcal A_D(n),
\qquad
C_D(t)=\sum_{D<k\le t}c_D(k),\quad
c_D(k)=\sum_{\substack{d\mid k\\d\le D}}\mu(d).
$$

There are two features to match. First, $C_D(t)$ grows along a line
up to a bounded rounding error. Second, adding up the areas under the
steps leaves a logarithmic term. Both are controlled by numbers
depending only on the cutoff,

$$
s=\sum_{d\le D}\frac{\mu(d)}d,\qquad
\ell=\sum_{d\le D}\frac{\mu(d)}d\log(h/d)-1.
$$

Use the two corrections

$$
\alpha=hs,\qquad \beta=\frac{h\ell}{\log 2},
\qquad q=\lfloor t/h\rfloor,
$$

$$
C^*(t)=C_D(\lfloor t\rfloor)-\alpha q-\beta(q\bmod 2).
$$

The first correction matches the slope. The second alternates between
zero and a constant. It changes the area without adding another slope.
For example, at $q=1,2,3,4$ we subtract respectively
$\alpha+\beta,2\alpha,3\alpha+\beta,4\alpha$.

To see why this pays for the area, write
$a=\alpha+\beta$ and $b=-2\beta$ so that we subtract
$a\lfloor t/h\rfloor+b\lfloor t/(2h)\rfloor$. These coefficients solve

$$
\frac ah+\frac b{2h}=s,\qquad -\frac b{2h}\log 2=\ell.
$$

The two spacings $h,2h$ ensure that neither correction needs a new row
above $J(n)$. [Lean verifies](analytic/RowCentre.lean) both identities
in the form needed for the estimate.

## What fits inside the allowance?

**1. Bound the weights.** For every integer $t\ge1$ we have
$C_D(t)=\sum_{d\le D}\mu(d)\lfloor t/d\rfloor-1$ by counting multiples.
Consequently $|C_D(t)-ts|\le h$, including $t=0$ by direct evaluation.
At $t=D$ the left prefix is zero, giving $|s|\le2$.

For $n\ge D$ summing the reciprocal weights instead gives

$$
\begin{aligned}
\sum_{D<k\le n}c_D(k)n/k
&=n\left(\sum_{d\le D}\frac{\mu(d)}d H_{\lfloor n/d\rfloor}-1\right)\\
&=n\left(s(\log(n/h)+\gamma)+\ell\right)+E,\qquad |E|\le D.
\end{aligned}
$$

Here $H_k$ is the harmonic sum. [The moment proof](analytic/RowMoment.lean)
uses $|x(H_{\lfloor x\rfloor}-\log x-\gamma)|\le1$ for $x\ge1$.
Taking $n=D$ makes the left side zero and gives $|\ell|\le5$.
Thus $|a|+|b|\le32h$. The slope identity and one unit of rounding
per correction now give **$|C^*(t)|\le33h$** for every integer $t\ge0$.
This also holds for real $t$ since all the steps are constant between
consecutive integers.

**2. Pay for the area.** Subtract $(1+\gamma) C_D(n)$ in the reciprocal
formula. The linear terms give

$$
\left|\mathcal A_D(n)-n\left(s(\log(n/h)-1)+\ell\right)\right|\le3h.
$$

For spacing $d=h$ or $2h$, the contribution removed from the prime sum
per unit coefficient is exactly

$$
\sum_{j\le J(n)}\Lambda(j)\lfloor n/(jd)\rfloor
=\log(\lfloor n/d\rfloor!).
$$

This follows by [grouping the lattice points by product](analytic/RowBlocks.lean).
For $n\ge2h$ each factorial logarithm differs from
$(n/d)(\log(n/d)-1)$ by at most $4+\log n$. The combination with
coefficients $a,b$ reproduces the displayed main term of the area
exactly. Therefore, putting $S^*(n)=\sum_{j\le J(n)}\Lambda(j)C^*(n/j)$,
the [unconditional estimate](analytic/RowCost.lean) is

$$
|T(n,D)-S^*(n)|\le 131h(1+\log n).
$$

**3. Remove the early and even rows.** The first $L$ rows cost at most
$33h\psi(L)\le198hL$. The only even prime powers are $2,4,8,\ldots$.
Together their $\Lambda$ weights sum to at most $\log J(n)$ when
$J(n)\ge1$. Thus [even allowing for both deletions](analytic/RowOdd.lean),

$$
|T(n,D)-R(n)|\le h(131+164\log n+198L).
$$

For the selected endpoints $m\le V\le y\le m^2$ eventually, and
$h\log m\le3W$. The error for the comparison is at most $7800W$ for
all sufficiently large $m$. The constant is deliberately loose.
The [previous signed criterion](analytic/DirectCriterion.lean)
then gives the equivalence at the top.

## Why short groups are insufficient

There are three distinct statements here.

- **Before centring**, give every row its actual strip of area.
  The [paper argument for the original rows](ROW-OBSTRUCTION.md)
  shows that short blocks all inherit a common linear contribution.
  Charging them separately can cost more than the allowance.
- **After centring**, [Lean bounds the total saving](analytic/RowEven.lean)
  for any choice of disjoint adjacent pairs by $2B\log J(y)$, where
  $B$ bounds the magnitude of the coefficient on the even rows.
  For the combined endpoints $B=99h$ suffices. After removing all even
  indices, pairs of neighbouring positions save exactly zero.
- **For wider groups**, a [separate paper proof](ROW-CORRECTED.md)
  shows that for every fixed $0<\varepsilon<1/2$, widths up to
  $D^{1/2-\varepsilon}$ cannot give a uniform bound on the sum of
  magnitudes, even with adaptive boundaries. It uses the
  [variation estimate in Lean](analytic/RowStrip.lean) and an analytic
  argument with zeta zeros. The latter part has not been formalised.

None of these lower bounds applies to the magnitude of the final
signed sum. They rule out specific ways of estimating it.

## Reproduce the comparison

The figure shows the single endpoint $y$ at the largest test height.
Write $\mathcal A^*$ for the area after changing the column
weights. With [the centred blocks](DIRECT.md#complete-blocks-cost-at-most-a-logarithm-each)
the exact identity is $T=S^*-\mathcal A^*+aB(n,h)+bB(n,2h)$. Numerically this is
$-159217.403-736.749+3177.978\approx-156776.174$.
The table uses **both** endpoints, with zero at all positions removed
from $R$. The last column minimises the sum of block magnitudes over
all consecutive groups up to width 32 by dynamic programming.

| $m$ | Nonzero rows | Signed $2R(y)-R(V)$ | Sum of magnitudes | Best through width 32 |
|---:|---:|---:|---:|---:|
| 69,694,507 | 527 | −17,798.825 | 2,163,279 | 1,671,034 |
| 87,931,248 | 585 | −26,928.245 | 2,695,464 | 2,076,871 |
| 178,490,000 | 803 | −193,990.495 | 9,691,269 | 7,042,570 |

These are floating-point checks at finite heights. The [scanner](row_scan.cpp)
records integer prefixes and two real coefficients per endpoint in
[row-scan.csv](row-scan.csv). The [Python check](row_checks.py)
compares the two formulas, tests all 6,144 cases with
$1\le D\le32,\ 1\le n\le192$ by direct summation and regenerates
the figure. Run with Python 3.10 or later and GCC.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv row_scan.cpp -o /tmp/row-scan
/tmp/row-scan < direct-scan.csv > /tmp/row-scan.csv
python3 row_checks.py /tmp/row-scan.csv --scanner /tmp/row-scan
```

## Where to look next

On $h\le t<2h$ the correction is constant and
$C^*(t)=M(D)-\alpha-\beta-M(t)$ with $M(t)=\sum_{k\le t}\mu(k)$.
Each further step in $t$ changes the weight by at most one.
The next question is how the **signed contribution of this entire
strip** interacts with the preceding strip $2h\le t<3h$.
The same Möbius values occur in both, with extra copies from doubling
in the second. Keeping those shared values together may reveal
cancellation that short groups of neighbouring $j$ cannot capture.

[The doubling calculation](FOLD.md) resolves this overlap, controls
the even columns across all strips and gives a test with both axes odd.
