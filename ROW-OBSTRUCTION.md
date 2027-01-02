# How far can neighbouring rows cancel?

Give each row its own strip of area. Combine neighbouring rows,
then charge the absolute value of each block. Can the blocks be
chosen so that the total cost fits $W=m\sqrt{\log m}$?

**Short blocks cannot do it, even if we choose their boundaries after
seeing every row.** In every sufficiently large [shaded band](DIRECT-LEVELS.md#a-window-with-only-one-prime-error)
there is a height where every such partition has the following lower
bounds. Here $D=\lceil m/\sqrt{\log m}\rceil$ and $W\asymp D\log D$.

| Maximum block length in rows | Lower bound on the sum of magnitudes |
|---|---|
| $\eta\log D$ for any fixed $0<\eta<1/2$ | $\gg_\eta D^{3/2}/\log D$ |
| $\kappa D^{1/10}$ for some absolute $\kappa>0$ | $\gg D^{13/10}/\log D$ |

Both costs exceed any constant multiple of $W$ as $D$ grows. This
paper argument is unconditional. It leaves the **signed** sum open.
Its cause is a shared slope across the rows. The [next calculation](ROWS.md)
removes that slope using two complete lattice blocks.

## Charge each row its own area

Use the [signed sum and cumulative weight](DIRECT.md) and put
$P_n(x)=C_D(\lfloor n/x\rfloor)$ for $x\ge1$. Each column $k>D$
contributes $c_D(k)$ from 1 through $n/k$. Integrating the columns gives

$$
\mathcal A_D(n)=\int_1^\infty P_n(x)\,dx-\gamma P_n(1).
$$

Take $P=2P_y-P_V$ and $J=\lfloor y/(D+1)\rfloor$. For each block
of integer rows $[a,b)$ set

$$
B(a,b)=\sum_{a\le j<b}\Lambda(j)P(j)-\int_a^b P(x)\,dx
       +\mathbf 1_{a=1}\gamma P(1).
$$

For any partition of $[1,J+1)$ with integer endpoints, the sum of
$B(a,b)$ is exactly $2T(y,D)-T(V,D)$. The question concerns the
larger quantity $\sum |B(a,b)|$. In a shaded band $y=V$, so $P=P_y$.
All blocks used for the lower bounds are away from the first row.

## What every early block inherits

Set $s_D=\sum_{d\le D}\mu(d)/d$. The divisor formula for $C_D$
gives, for $1\le x\le n$,

$$
P_n(x)=\sum_{d\le D}\mu(d)\left\lfloor\frac{n}{dx}\right\rfloor-1
      =\frac n x s_D+O(D+1).
$$

Consequently, for $2\le a<b\le V$,

$$
B(a,b)=(2y-V)s_D\,\Delta(a,b)
       +O\left(D\left(b-a+\sum_{a\le j<b}\Lambda(j)\right)\right),
\qquad
\Delta(a,b)=\sum_{a\le j<b}\frac{\Lambda(j)}j-\log(b/a). \tag{1}
$$

**Every fixed block here has $\Delta(a,b)\ne0$.** Each prime $p$
that occurs on the left of the subtraction has coefficient
$\sum_{a\le p^h<b}p^{-h}$ on $\log p$. It is positive and strictly
below 1, even for $p=2$. The coefficients in $\log(b/a)$ are
integers. Equality would contradict unique factorisation after
clearing denominators and exponentiating. If there is no prime power,
the discrepancy is $-\log(b/a)<0$.

We will prove below that in every large shaded band there is a height with

$$
|s_D|\gg D^{-1/2},\qquad
M:=|(2y-V)s_D|\gg D^{3/2}/(\log D)^2. \tag{2}
$$

The second bound follows from $y\asymp V\asymp D^2/(\log D)^2$.
At this height even one fixed block as above would exceed the budget.
To treat moving partitions we need quantitative estimates.

## Short blocks leave whole strips empty

Fix $\eta<\alpha<\beta<1/2$. Consider disjoint intervals $[X,2X)$
with $X$ a power of two and $D^\alpha\le X<2X\le D^\beta$.
They lie well inside the available rows because $J\asymp D/(\log D)^2$.

By the [prime number theorem](https://dlmf.nist.gov/27.2#E3)
each interval contains $(1+o(1))X/\log X$ prime powers. Exponents
at least two add at most $O(\sqrt X\log X)$ locations. Blocks of
length at most $\eta\log D$ containing one of those prime powers
cover at most $(\eta/\alpha+o(1))X$ rows. Discard also the two
possible boundary blocks. A positive fraction of the rows still
belong to whole blocks containing no prime power.

On these blocks $B(a,b)=-\int_a^b P(x)\,dx$. The slope term in $P$
has fixed sign and magnitude at least $M/(2X)$, which dominates the
$O(D)$ error by (2). Each interval therefore contributes $\gg M$
in magnitudes. Adding over $\asymp\log D$ intervals proves the first
bound in the table.

## Even some polynomially growing lengths fail

The next argument uses the fact that a block length is an integer.
Let $U=\kappa D^{1/10}$, $X=\lfloor D^{3/10}/\log D\rfloor$ and
$K=\lceil4U/\log X\rceil$. We choose $\kappa>0$ sufficiently small
and then take $D$ large. For each fixed $\kappa$, eventually
$K\le5U/\log X$, so the constants multiplying $\kappa^2$ and
$\kappa^3$ below can be chosen independently of $\kappa$. Assume
all lengths are at most $U$.

At least half the integer rows $x$ in $[X,2X)$ satisfy

$$
\operatorname{dist}(r\log x,\mathbb Z)\ge\frac{1}{100K}
      \quad(1\le r\le K). \tag{3}
$$

Indeed for each $r$ the excluded set on the $\log x$ axis lies in
at most $r+2$ intervals of length $2/(100Kr)$. Returning to $x$
multiplies lengths by at most $2X$. Rounding to integer counts and
summing over $r$ excludes at most $12X/100+O(K^2)$ rows.

Discard boundary blocks and any block containing a prime power of
exponent at least two. This removes $O(U+U\sqrt X\log X)=o(X)$ rows.
There are still $\gg X/U$ whole blocks containing a row $x$ as in (3).
Take one such block, let $\ell=b-a$ and let $r$ be its number of primes.
All its nonzero contributions come from primes.

For $1\le r\le K$, the mean value theorem applied to $\log t/t$
and $1/t$ gives

$$
x\Delta(a,b)=r\log x-\ell+
O\left(\frac{rU\log X+U^2}{X}\right)
=r\log x-\ell+O(U^2/X).
$$

Here $KU^2/X=O(\kappa^3)$, so (3) gives $|x\Delta|\gg 1/K$ for
small enough $\kappa$. For $r=0$ the integral alone gives
$|x\Delta|\ge\ell/2$. For $r>K$ use $x/j\ge1-U/X$ and
$x\log(b/a)\le (1+U/X)\ell$. Since $r\log X>4U$, these give
$x\Delta\gg r\log X$.

For $r\le K$ the error in (1) is $O(DU)$. Relative to $M/(XK)$
this costs at most

$$
O\left(\frac{DUXK}{M}\right)=O(\kappa^2)
$$

by (2). For $r>K$ the relative error is $O(DX/M)=o(1)$.
Thus for a fixed small enough $\kappa$ every retained block costs
$\gg M/(XK)$. Summing gives $\gg M/(UK)\gg D^{13/10}/\log D$.
This argument supplies a sufficient range for failure. It does
not identify the best possible exponent.

## Why every large band contains a large slope

We give the analytic step in (2) explicitly. Put
$G(u)=s_{\lfloor e^u\rfloor}$ for $u\ge0$. We have $|G(u)|\le1+u$.
For $\Re s>0$ the [Möbius Dirichlet series](https://dlmf.nist.gov/27.4#E5)
gives

$$
F(s)=\int_0^\infty G(u)e^{-su}\,du=\frac{1}{s\zeta(1+s)}.
$$

The [simple pole at 1](https://dlmf.nist.gov/25.2) makes $s=0$
removable. By [existence and symmetry of nontrivial zeros](https://dlmf.nist.gov/25.10),
$F$ has a pole $\lambda$ with $-1/2\le\Re\lambda<0$.
No assumption about the multiplicity is needed.

Use the [Gaussian window argument](DIRECT-WINDOW.md#two-evaluations-of-one-integral)
with centre $T$, $\delta=1/50$, $a=\delta^2/64$ and kernel
$\exp(T(s-\lambda)+aT(s-\lambda)^2)$. Take a rectangle with vertical
sides $-1<\sigma_0<\Re\lambda$ and 2, symmetric in height about
$\Im\lambda$. Avoid poles on the boundary and take the height large
enough for exponential decay along the horizontal sides. Multiply
$F$ by a fixed polynomial cancelling each other pole inside to its
full order and reducing $\lambda$ to a simple pole. The vertical
integral on the right divided by $2\pi i$ tends to the resulting
nonzero residue by the same contour shift.

On inserting the Laplace integral, the absolute value is bounded
by a constant times

$$
\int_0^\infty |G(u)|e^{-\Re(\lambda)u}
 (1+|u-T|/T)^q \frac{e^{-(u-T)^2/(4aT)}}{\sqrt{4\pi aT}}\,du,
$$

where $q$ is the polynomial degree. The part with $|u-T|>\delta T$
tends to zero by the Gaussian tail estimate in the linked proof,
since $-\Re\lambda\le1/2$. Inside, the Gaussian has uniformly bounded
polynomial moments for $T\ge1$. Thus for **every sufficiently large**
$T$ there exists $|u-T|\le\delta T$ with $e^{u/2}|G(u)|\gg1$.

For a band indexed by the power of two $P_0$ take $T=7P_0/150$.
Every large integer $D=\lfloor e^u\rfloor$ occurs as
$\lceil m/\sqrt{\log m}\rceil$, since the unrounded function grows
to infinity with derivative eventually between zero and one.
Then $\log m=u+O(\log u)$. Consequently
$15(1+\lfloor\log m\rfloor)/P_0$ lies between $343/500+o(1)$ and
$357/500+o(1)$, strictly inside $[2/3,11/15]$ for large $P_0$.
This proves (2) in the required band.

The obstruction concerns only literal strips of area charged in
separate blocks. Cancellation between blocks remains possible.
The proof gives no lower bound for the signed remainder or for the
[rows after the slope is removed](ROWS.md).
