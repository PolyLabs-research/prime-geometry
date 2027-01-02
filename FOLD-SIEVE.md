# How much of the lattice can we remove at once?

The [doubling argument](FOLD.md) pays for every even column.
It works for multiples of any one integer above 1. For several
integers the progressions overlap. Inclusion–exclusion gives an
explicit price for removing their union.

Here are two consequences. At the original cutoff we can control
the signed contribution of a set of columns of density tending to
one at a cost $y^{1/2+o(1)}$. To keep the exact allowance
$W\asymp\sqrt y(\log y)^2$, we can lower the cutoff and use a
different set of column weights. The remaining signed estimate is
still equivalent to RH.

The finite sieve bounds and the equivalence with a variable cutoff
are proved in Lean. The size comparisons and density arguments here
are on paper.

## How large is the even part before cancellation?

Use the [column weights and selected endpoints](FOLD.md#rows-columns-and-the-target).
Extend $F_n(k)$ by zero for $k>n$. For the combined endpoints put

$$
b_k=c_D(k)\big(2F_y(k)-F_V(k)\big).
$$

Equation (1) of [the multiple calculation](FOLD.md#from-a-strip-to-all-multiples)
implies

$$
\left|\sum_{\substack{D<k\le y\\2\mid k}} b_k\right|
\le 3D(1+\log y)=O(\sqrt y(\log y)^2).
$$

The individual magnitudes on these **same** even columns satisfy

$$
\sum_{\substack{D<k\le y\\2\mid k}} |b_k|
\gg \frac{y}{(\log y)^2}. \tag{1}
$$

Indeed $y\asymp D^2/(\log D)^2$. Take primes $p$ and $r$ with

$$
0.8D<p\le D,\qquad 0.45y/p<r\le0.5y/p.
$$

Eventually both primes are odd and $r<D/2$. For $k=2pr$ we get
$0.9y<k\le y$. The only divisor of $pr$ in $(D/2,D]$ is $p$.
Thus $c_D(k)=\mu(p)=-1$ by the [prime band identity](analytic/SharedStrip.lean).
All these columns are distinct because $p$ is the larger prime.
By the [prime number theorem](https://dlmf.nist.gov/27.2#E3) there
are $\gg D/\log D$ choices for $p$ and
$\gg (y/D)/\log(y/D)$ choices for $r$ per $p$. The latter estimate
is uniform since $y/p$ tends to infinity uniformly and the interval
is a fixed fraction of that argument.

Finally $\psi(\lfloor y/k\rfloor)=0$. For $k>V$ the reading is
$2(1+\gamma-y/k)>1/4$. For $k\le V$ it is
$1+\gamma-(2y-V)/k\ge 1+\gamma-(2y-k)/k>1/4$.
This proves (1). There is a genuine saving in the exponent of $y$
on summing with signs over a full progression. The calculation gives
no such upper bound on the odd complement.

## The cost of a finite sieve

For any finite set $S$ of integers above 1 put

$$
\begin{aligned}
\mathcal K(S)&=\{k\ge1\mid q\nmid k\ \text{for all }q\in S\},\\
T_S(n,U)&=\sum_{\substack{U<k\le n\\k\in\mathcal K(S)}}c_U(k)F_n(k),\\
N(U,S)&=\#\{1\le d\le U\mid d\in\mathcal K(S),\ \mu(d)\ne0\}.
\end{aligned}
$$

The [finite estimate](analytic/FoldSieve.lean) for $n,U\ge1$ is

$$
|F_n(1)+T_S(n,U)|\le 2^{|S|} N(U,S)(1+\log n). \tag{2}
$$

Expand $c_U$ by divisors. The term $k=1$ survives, and the terms
from 2 through $U$ vanish. If any $q\in S$ divides $d$, every
multiple of $d$ has already been excluded. For each remaining
squarefree $d$, excluding multiples of $q$ subtracts a complete
block at $\operatorname{lcm}(d,q)$. Repeating for every exclusion
gives at most $2^{|S|}$ blocks, each of magnitude at most
$1+\log n$. Overlapping or composite moduli are allowed.

### Keeping the original cutoff

With $U=D$, expand only the **union** of the excluded progressions.
Every nonempty intersection is the progression of multiples of an
LCM greater than one. By [the single-progression bound](analytic/FoldMultiple.lean),

$$
|T(n,D)-T_S(n,D)|\le (2^{|S|}-1)D(1+\log n).
$$

For the two endpoints combined this costs at most
$3(2^{|S|}-1)D(1+\log y)$. Every fixed finite list therefore fits
$O(W)$, with the implicit constant depending on its length.

Now take $S$ to be all primes up to $Z=\lfloor\log D\rfloor$.
Write $r=\pi(Z)$. The prime number theorem gives
$r=O(\log D/\log\log D)$, so $2^r=D^{o(1)}$. The cost is at most
$y^{1/2+o(1)}$. This bound permits a loss larger than any fixed power
of $\log y$, so it does not by itself fit $W$.

How many positions remain? For $n=y$ or $V$, counting multiples and
allowing two units of rounding error for each subset gives

$$
\frac{\#\{D<k\le n\mid k\in\mathcal K(S)\}}{n-D}
=\prod_{p\le Z}(1-1/p)+O\left(\frac{2^r}{n-D}\right).
$$

The reciprocal product contains the full harmonic sum through $Z$
when its geometric series are multiplied out. Hence the displayed
fraction tends to zero. This counts positions regardless of whether
their original weights vanish. The remaining set includes every
prime above $D$ through $n$.

For $y=243{,}062{,}439{,}727$ and $D=40{,}948{,}368$, the seven primes
through 17 leave $43{,}871{,}541{,}487$ of the $243{,}021{,}491{,}359$
positions in $(D,y]$. That excludes **81.94746%**. The [integer
check](fold_checks.py) uses inclusion–exclusion. It does not estimate
the weighted sum from this percentage.

### Keeping the original allowance

Let $S=S(m)$ and $U=U(m)\ge1$ vary with height. Suppose eventually

$$
2^{|S|}N(U,S)\le D.
$$

By (2) and the unsieved [complete-block estimate](analytic/DirectQuot.lean),

$$
|T(n,D)-T_S(n,U)|\le 2D(1+\log n).
$$

The exceptional $F_n(1)$ cancels exactly. Consequently
[`fold_sieved_iff_RH`](analytic/FoldCriterion.lean) proves

$$
|2T_S(y,U)-T_S(V,U)|=O(W)\quad\Longleftrightarrow\quad\mathrm{RH}.
$$

For the same growing set of primes a simple choice is
$U=\lfloor D/2^r\rfloor$. This is eventually positive and
$U=D^{1-o(1)}$. The remaining fraction still tends to zero by the
same count with $U$ in place of $D$. At the large example this choice
gives **$U=319{,}909$**. It changes both the weights and the starting
column. In particular the possible prime-power row range now goes
up to $\lfloor n/(U+1)\rfloor$, which can be much larger.

The two conclusions have different costs. Only the first one
controls the removed part at the **unchanged** cutoff. The second
one preserves the RH scale by changing the comparison.
