# Why short groups cannot finish the corrected estimate

The [corrected comparison](ROWS.md) leaves a sum of weighted prime-power
rows. Even after removing the slope and the logarithmic moment, we
cannot get the required estimate by adding the magnitudes of short
groups. The obstruction holds even when the boundaries can be
chosen after all the signs are known. The signed estimate remains open.

This is a paper proof. Lean checks the [variation within a strip](analytic/RowStrip.lean)
and the [bound for disjoint pairs](analytic/RowEven.lean). The lower
bounds and the analysis with zeta zeros below are outside Lean.

## Which sum is too large?

Use the [selected endpoints](DIRECT.md#which-comparison) at height $m^2$.
Write $D=\lceil m/\sqrt{\log m}\rceil$, $h=D+1$, $J=\lfloor y/h\rfloor$
and $W=m\sqrt{\log m}\asymp D\log D$. For real $x\ge0$ set

$$
C^*(x)=C_D(\lfloor x\rfloor)
 -\alpha\lfloor x/h\rfloor
 -\beta\big(\lfloor x/h\rfloor-2\lfloor x/(2h)\rfloor\big).
$$

Here $C_D(t)=\sum_{D<k\le t}\sum_{d\mid k,\,d\le D}\mu(d)$.
The two coefficients are

$$
\alpha=h\sum_{d\le D}\frac{\mu(d)}d,\qquad
\beta=\frac{h}{\log 2}
 \left(\sum_{d\le D}\frac{\mu(d)}d\log(h/d)-1\right).
$$

Let $Q_m(j)=2C^*(y/j)-C^*(V/j)$ and $w_m(j)=\Lambda(j)Q_m(j)$.
Recall that $\Lambda(p^a)=\log p$ for prime powers and is zero at
all other positive integers. The competing quantities are

$$
\left|\sum_{j=1}^J w_m(j)\right|,\qquad
U(m)=\sum_{j=1}^J |w_m(j)|,\qquad
U_{\mathcal P}(m)=\sum_{B\in\mathcal P}\left|\sum_{j\in B}w_m(j)\right|.
$$

For the odd version replace $w_m(j)$ throughout by zero at $j\le L$
and at every even index, with $L=1+\lfloor\log m\rfloor$.

Here $\mathcal P$ partitions $1,\ldots,J$ into consecutive blocks.
Width counts **all integer positions**, including positions with
zero weight. The partition may depend on the data.

**Result.** Fix $0<\varepsilon<1/2$ and allow widths up to
$D^{1/2-\varepsilon}$. For every $C>0$, in every sufficiently large
[shaded band](DIRECT-LEVELS.md#a-window-with-only-one-prime-error)
there is a height at which **every** allowed partition satisfies

$$
U_{\mathcal P}(m)> C D^{3/2-\varepsilon}.
$$

In particular no such grouping gives a uniform $O(W)$ bound. This
holds also if the summands at even indices and at $j\le L$ are first
set to zero as in the [Lean criterion](analytic/RowCriterion.lean).
It gives no lower bound on the fully signed quantity.

We first give a separate, explicit estimate for pairs, then prove
the obstruction for variable widths. We give both the argument for
all heights together and its localisation to individual shaded bands.

## How much can pairing save?

Suppose all widths are at most two. Each pair contains an even
index, whose contribution is zero unless it is a power of two.
The triangle inequality bounds the saving on each pair by twice the absolute value of its even term. Thus

$$
0\le U(m)-U_{\mathcal P}(m)
\le 2\log 2\sum_{1\le a\le\log_2 J}|Q_m(2^a)|
\ll D\log J\ll W. \tag{1}
$$

For the uniform bound used here, $\alpha,\beta=O(D)$ by the moment
estimates. One elementary verification is to put $a=\sum_{d\le D}\mu(d)/d$.
The identity $\sum_{d\le D}\mu(d)\lfloor D/d\rfloor=1$ gives $|Da-1|\le D$.
Similarly $\sum_{d\le D}\mu(d)H_{\lfloor h/d\rfloor}/d=1-\mu(h)/h$
by collecting equal products, where $H_\ell$ is the harmonic sum.
Replacing $H_{\lfloor h/d\rfloor}$ by $\log(h/d)+\gamma$ costs
$O(d/h)$ inside each summand before weighting, hence $O(1)$ in total.
This bounds $\beta/h$. Finally $C_D(\lfloor x\rfloor)=ax+O(D+1)$ for
$x\ge1$ by counting multiples of each divisor. The $\alpha$ term
subtracts $ax+O(D)$ and the factor multiplying $\beta$ is zero or one.
Thus $C^*(x)=O(D)$ everywhere.

If the even terms have already been removed, pairing saves exactly
zero. For wider groups we use a different argument, valid even for
arbitrary $\alpha,\beta$ common to the two endpoints at each height.

## The strip where only the Mertens function varies

Write $M(x)=\sum_{d\le x}\mu(d)$. For $D<k\le2D$ all proper divisors
of $k$ are at most $D$, so their Möbius sum is $-\mu(k)$. In particular,

$$
C^*(x)=M(D)-\alpha-\beta-M(x)
\quad\text{if}\quad D+1\le x\le2D. \tag{2}
$$

Let $A,b$ be the denominators with $y=\lfloor m^2/b\rfloor$ and
$V=\lfloor m^2/A\rfloor$. By the [level geometry](DIRECT-LEVELS.md),
for all sufficiently large levels both are constant on each level,
$b\asymp(\log m)^3$ and $1\le r=A/b\le1.35$. The width bound follows
from the limiting upper ratio $3\sqrt3/4$ and the vanishing rounding error.
At a prime $p$, put $k=m^2/(bp)$, a real number. Nested integer division
gives $\lfloor y/p\rfloor=\lfloor k\rfloor$ and
$\lfloor V/p\rfloor=\lfloor k/r\rfloor$. If both arguments are in (2),

$$
Q_m(p)=M(D)-\alpha-\beta-\big(2M(k)-M(k/r)\big). \tag{3}
$$

The first three terms are constant in $p$. Subtracting two prime rows
at the same height removes all three.

## Test every scale with many primes

Put $\sigma=1/2-\varepsilon$. First suppose that at every large $m$
one can choose a partition of width at most $D^\sigma$ with
$U_{\mathcal P}(m)\ll D^{1+\sigma}$. Fix an arbitrary large real $X$.
We choose a real centre $m_0$ such that throughout
$\mathcal I=[0.996m_0,1.004m_0]$ the level is fixed and

$$
1.5\le X/D(m)\le1.7
\qquad (m\in\mathcal I\cap\mathbb N).
$$

Indeed solve $s/\sqrt{\log s}=X/1.6$ on the increasing branch and
move $\log s$ by at most $0.01$ to a point at distance at least
$0.01$ from every integer. Exponentiate to get $m_0$. The variation
of $m$ from $s$ by at most $2\%$ and the rounding of $D$ fit inside
the indicated margins for large $X$.

Set $P=m_0^2/(bX)\asymp X/(\log X)^2$. For every prime $p$ between
$P$ and $1.001P$ and every $m$ in this interval, $k/X$ lies between
$0.99$ and $1.01$. Both $k$ and $k/r$ are strictly inside the strip
in (2), with a margin proportional to $D$. In particular $p\le J$.

By the [prime number theorem](https://dlmf.nist.gov/27.2#E3), there
are $\asymp P/\log P$ such primes. We now bound the cost on these
primes even when the partition is adaptive.

### Why the block boundaries cannot help on this strip

Consider all blocks meeting one of the primes in $[P,1.001P]$.
Because $D^\sigma=o(P)$, every row in these blocks is still inside
the strip with room to spare. For any two indices $i,j$ in one block,
the change in the real argument $m^2/(bj)$ is at most
$O((X/P)|i-j|)$, and likewise for $m^2/(Aj)$. Formula (3) holds
for these integer indices just as for primes. Using
$|M(u)-M(v)|\le |u-v|+1$ gives

$$
|Q_m(i)-Q_m(j)|\ll 1+(X/P)D^\sigma\ll X^\sigma(\log X)^2.
$$

For a block with nonnegative weights $w_j$, if $|Q_j-c|\le R$ then

$$
\sum w_j|Q_j|\le\left|\sum w_j Q_j\right|+2R\sum w_j .
$$

Indeed the two sides before the error term are both within
$R\sum w_j$ of $|c|\sum w_j$. Use the [group estimate](analytic/RowStrip.lean)
with $c$ equal to one reading in the block. Take $w_j=\Lambda(j)$
or set it to zero on omitted rows. The test primes are retained since
$P\gg L$ and they are odd. All selected blocks lie within $[1,2P]$,
so their total mass is $O(P)$ by the elementary Chebyshev bound.
Consequently

$$
\sum_{P\le p\le1.001P}\log p\,|Q_m(p)|
\le U_{\mathcal P}(m)+O(P X^\sigma(\log X)^2)
\ll X^{1+\sigma}.
$$

This argument only requires the width bound for blocks meeting these
test primes. It imposes no restriction on how the other blocks are
chosen. Now average over integer heights in $\mathcal I$ and over
the test primes. At least half these primes satisfy

$$
\frac{1}{|\mathcal I\cap\mathbb N|}
 \sum_{m\in\mathcal I\cap\mathbb N}|Q_m(p)|
\ll X^{1+\sigma}/P\ll X^\sigma(\log X)^2. \tag{4}
$$

Call them good primes. No prime distribution estimate in short intervals
will be needed.

## Compare close dilations of a smooth average

Take a smooth function $\phi$ supported in $(0.999,1.001)$ and write

$$
G(X)=\int_0^\infty\phi(t)M(Xt)\,dt,\qquad
F(\lambda)=2G(\lambda X)-G(\lambda X/r).
$$

For any two good primes $p_0,p_i$ put $\lambda_i=p_0/p_i$. Then

$$
|F(\lambda_i)-F(1)|\ll_\phi X^\sigma(\log X)^2. \tag{5}
$$

To prove this, subtract (3) at the two primes and apply (4). After
the constant cancels, the difference involves just four values of
$M$ at arguments proportional to $m^2$. Integrating that difference
over real $m$ in $\mathcal I$ in place of summing over integers costs
$O(1)$ in the mean, including the end cells of length at most one. Indeed moving $m$ by at most one moves each
argument by $O(X/m_0)=O(1)$ and $|M(u)-M(v)|\le|u-v|+1$.
For $t=m^2/(bp_0X)$ the image of $\mathcal I$ contains the support
of $\phi$, and $dt/dm\asymp1/m_0$. Multiplying by the bounded test
function and changing variables now gives (5).

To recover a derivative, fix $\delta=\varepsilon/2$ and an integer
$q$ with $q\delta\ge1$. Divide the prime interval into at most
$O(P^\delta)$ subintervals of length at most $P^{1-\delta}$. One
contains $\gg P^{1-\delta}/\log P$ good primes. Choose $q+1$ of
them, $p_0,\dots,p_q$, separated by at least
$c_q P^{1-\delta}/\log P$ by taking evenly spaced ranks.
The numbers $z_i=P^\delta(\lambda_i-1)$ are bounded, include
$z_0=0$, and have pairwise distances $\gg_q 1/\log P$.

Every fixed-order derivative of $F$ is $O_{\phi,q}(X)$ near 1.
For example, in $G(\lambda X)$ change variables to integrate
$M(Xu)\phi(u/\lambda)/\lambda$ and differentiate only the smooth
factor. Taylor expand $F(1+P^{-\delta}z)-F(1)$ in $z$ through
degree $q$. At the $q+1$ nodes the polynomial is bounded by

$$
O_{\phi,q}\!\left(X^\sigma(\log X)^2 + X P^{-(q+1)\delta}\right)
$$

by (5) and the Taylor remainder. The linear coefficient of each
Lagrange basis polynomial is $O_q((\log P)^q)$ since its numerator
has bounded coefficients and its denominator is the product of $q$
node separations. The linear coefficient in the Taylor polynomial
is $P^{-\delta}F'(1)$. Consequently

$$
|F'(1)|\ll_{\phi,q}
  \left(P^\delta X^\sigma(\log X)^2+X P^{-q\delta}\right)(\log P)^q
\ll_{\phi,\varepsilon} X^\eta,
\quad \eta=1/2-\varepsilon/4. \tag{6}
$$

Here $\sigma+\delta=1/2-\varepsilon/2$ leaves room for the fixed powers
of logarithms. The implicit constant is uniform in $X$ and in the
selected ratio $r$.

## A contradiction from one zeta zero

Let $H(X)=XG'(X)$. Equation (6) says
$|2H(X)-H(X/r)|\ll X^\eta$ for **every** sufficiently large $X$.
Although $r$ may vary with $X$, we always have $X/r\le X$. Taking the
running supremum of $|H|$ through $X$ therefore gives
$\sup_{0<u\le X}|H(u)|\ll X^\eta$. Indeed $H$ vanishes near zero,
is bounded on compact intervals and at each large argument its absolute
value is at most half the running supremum plus $O(X^\eta)$.
Integrating $G'(X)=H(X)/X$ gives $G(X)=O(X^\eta)$.

For $\Re s>1$, absolute convergence and the [Dirichlet series for the
Möbius function](https://dlmf.nist.gov/27.4#E5) give

$$
s\zeta(s)\int_0^\infty G(X)X^{-s-1}\,dX
 =\int_0^\infty\phi(t)t^s\,dt.
$$

Indeed each $d$ in $M(Xt)$ enters at $X=d/t$. The Mellin integral
on the left is now holomorphic for $\Re s>\eta$ by the derived bound.
By [continuation of zeta](https://dlmf.nist.gov/25.2) the identity
holds there away from $s=1$. By the [existence and symmetry of nontrivial
zeros](https://dlmf.nist.gov/25.10), take a zero $\rho$ with
$\Re\rho\ge 1/2>\eta$. We may choose $\phi$ nonnegative, nonzero and
supported so close to 1 that $\Re(t^\rho)>0$ on its support. Then
the right side has positive real part while the left side vanishes.
This rules out the proposed estimate over all sufficiently large heights.

## A failure inside every large shaded band

Fix $C$ and suppose there are arbitrarily large shaded bands in which
every height has some allowed partition costing at most $CD^{1+\sigma}$.
Let $P_0$ be the power of two indexing such a band and $T=7P_0/150$.
For **every** $X$ with $|\log X-T|\le T/50$, the interval $\mathcal I$
chosen above lies entirely in this band for all large $P_0$. Indeed
$\log m=\log X+O(\log\log X)$ uniformly there, so the level position
$15L/P_0$ ranges between $343/500+o(1)$ and $357/500+o(1)$. Both are
strictly inside $[2/3,11/15]$ in the limit.

In particular $r=1$. All steps through (6) concern only heights
in $\mathcal I$. Thus (6) gives $|H(X)|\ll X^\eta$ uniformly in these
windows, with no running maximum and with no assumed bound in the gaps.

To see the contradiction, set $\Phi(s)=\int_0^\infty \phi(t)t^s\,dt$
and take the same $\rho$ and $\phi$ as above. By integration by parts
and the Mellin identity for $G$, for $\Re s>1$ we have

$$
\int_0^\infty H(X)X^{-s-1}\,dX=\frac{\Phi(s)}{\zeta(s)}.
$$

The boundary terms vanish since $G$ is zero near zero and $O(X)$ at
infinity. Also $H(X)=O(X)$ by differentiating the smooth kernel as
above. With $X=e^u$, restricting to $u\ge0$ changes the transform
by an entire function since $H$ vanishes near zero. The transform
therefore has a pole at $\rho$.

Apply the [Gaussian window argument](DIRECT-WINDOW.md#two-evaluations-of-one-integral)
to $H(e^u)$ and that pole, choosing a vertical side strictly between
$\eta$ and $\Re\rho$. As in the [slope argument](ROW-OBSTRUCTION.md#why-every-large-band-contains-a-large-slope),
use a polynomial with a zero of order one less than the pole order
at $\rho$, cancelling all other poles inside the rectangle to their
full order. The shifted integral tends to a nonzero residue. On the
real side the part inside the window tends to zero because
$e^{-\Re\rho\,u}|H(e^u)|\ll e^{-(\Re\rho-\eta)u}$ there. The part
outside tends to zero by the global $O(e^u)$ bound and the Gaussian.
This contradiction proves the stated result in every large band.

The exponent $1/2$ is a limit of this proof. We have not shown that
any particular larger width suffices.
