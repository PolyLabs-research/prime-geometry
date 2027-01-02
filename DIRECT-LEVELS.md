# How often do the two endpoints coincide?

The [surviving comparison](NEST-CONVERSE.md) reads $2E(y)-E(V)$,
where $E(n)=\theta(n)-n$ and $V\le y$. Whenever $y=V$, we are
asking for a bound on **one prime error**. There is no second
interval to help through cancellation.

In every sufficiently large complete block of levels defined below,
the endpoints differ in exactly two runs. Together they occupy about
**22.85%** of the levels in the limit. Even at their widest separation,
the limiting upper ratio of $y$ to $V$ is $3\sqrt{3}/4$, about $1.299$.

![The endpoint ratio stays at one except on two runs in each large block of levels. It peaks near 1.299 on the first run and 1.225 on the second.](figures/direct-levels.svg)

The dots use the exact denominators at all 546 levels of the block
$P=16384$, before rounding the prime-counting arguments. The labels
1.299 and 1.225 give the limiting peaks as $P$ grows. The [verification
script](direct_checks.py) also checks five other blocks, covering 8,602
levels in total across the six blocks.

This is a paper argument about the [direct geometric approach](DIRECT.md).
The linked Lean results supply its inputs. The uniform prime error
bound remains open.

## One block and four possible widths

All logarithms without a base are natural. A height $m$ lies in level
$L=1+\lfloor\log m\rfloor$. Put $Q=15L$. For a power of two $P$, take
the complete block

$$
\mathcal B_P=\{L\in\mathbb N\mid P/2<15L<P\},\qquad z=Q/P.
$$

Each level belongs to one block since $15L$ cannot be a power of two.
The spacing in $z$ is $15/P$. We count each **level** once, regardless
of how many integer heights it contains.

For sufficiently large levels the [cubic cutoff](analytic/ShiftLimit.lean),
[depth formula](analytic/FrontParity.lean) and
[front window](analytic/FrontInterval.lean) give

$$
R=\left\lceil\frac{Q^2}{27}-\frac Q3\right\rceil,
\qquad R<d<e\le R+\frac{Q}{60},\qquad A=Qe.
$$

Here $d,e$ are the first two surviving indices after $R$. The cutoff
and the indices are constant within a level. Both $R$ and $e$ are
nondecreasing across large levels by the
[height calculation](analytic/NestHeight.lean), so $A$ increases strictly.
Since $R<Q^2/27-Q/3+1$ and $e\le R+Q/60$, both $R$ and $e$ are less
than $Q^2/27$. In particular

$$
\frac{z(z-9/P)}{27}\le\frac R{P^2}<\frac{z^2}{27},
\qquad
\frac{z^2(z-9/P)}{27}<\frac A{P^3}<\frac{z^3}{27}. \tag{1}
$$

The [selected width](analytic/NestConverse.lean) is $u=pI$. Here $I$
is the largest power of two at most $R$, and $p$ is $P$ for $z<3/4$
and $3P/2$ for $z>3/4$. Equality at $3/4$ is impossible since $5\mid Q$.

By (1), $P^2/128\le R<P^2/16$ throughout every sufficiently large
block. Thus $I$ changes only when $R$ reaches $P^2/64$ and $P^2/32$.
Write

$$
\alpha=\sqrt{27/64}\approx0.649519,\qquad
\beta=\sqrt{27/32}\approx0.918559.
$$

The first change occurs just after $\alpha$ and the second just after
$\beta$. More precisely, for $x=\alpha$ or $\beta$, the threshold
$R/P^2\ge x^2/27$ fails when $z\le x$ and holds when $z\ge x+9/P$,
by (1). There is at most one grid point in the intervening strip.

| Portion of the block | $p/P$ | $I/P^2$ | $u/P^3$ |
| --- | --- | --- | --- |
| Before the first change of $I$ | $1$ | $1/128$ | $1/128$ |
| After that change, below $3/4$ | $1$ | $1/64$ | $1/64$ |
| Above $3/4$, before the second change of $I$ | $3/2$ | $1/64$ | $3/128$ |
| After the second change of $I$ | $3/2$ | $1/32$ | $3/64$ |

## Where the two runs start and end

Recall $V=\lfloor m^2/A\rfloor$ and $y=\lfloor m^2/\min(A,u)\rfloor$.
When $u\ge A$ we have $y=V$. When $u<A$, the unrounded difference is
at least $m^2/A^2$, which eventually exceeds one because $A\asymp L^3$
and $m\ge\exp(L-1)$. Thus $y>V$ holds exactly when $A>u$ at all
large levels. Equality $A=u$ is excluded by $5\mid A$ and $5\nmid u$.

On the second portion, $A/P^3<z^3/27<(3/4)^3/27=1/64$.
On the fourth, $A/P^3<1/27<3/64$. Both give a single endpoint.
The other two portions have thresholds

$$
a=\sqrt[3]{27/128}\approx0.595275,\qquad
b=\sqrt[3]{81/128}\approx0.858536.
$$

On the first portion take $x=a$ and on the third take $x=b$.
Then $u/P^3=x^3/27$. By (1) we have $A<u$ for $z\le x$ and $A>u$
for $z\ge x+9/P$. Since

$$
1/2<a<\alpha<3/4<b<\beta<1,
$$

each crossing is strictly inside its portion for large $P$. Since $A$
increases while $u$ is fixed there, each portion gives exactly one
contiguous run with $y>V$. Up to at most one grid point per boundary
the runs are $(a,\alpha)$ and $(b,\beta)$.

The number of levels with distinct endpoints is therefore

$$
\frac P{15}\big((\alpha-a)+(\beta-b)\big)+O(1).
$$

Dividing by $|\mathcal B_P|=P/30+O(1)$ gives a limiting fraction of
$2(\alpha-a+\beta-b)=0.2285332599\ldots$ **per complete block**.
This calculation only concerns the specified blocks of levels.

## How wide can the extra interval be?

Rounding the two arguments changes their ratio by $O(A/m^2)$,
uniformly since $A/u$ is bounded. With $c=u/P^3$ from the table,

$$
\frac yV=\max\left(1,\frac{z^3}{27c}\right)+O(1/P).
$$

On the first run the largest limiting value is
$128\alpha^3/27=2\alpha=3\sqrt3/4$. On the second it is
$128\beta^3/81=4\beta/3=\sqrt{3/2}$. In both cases the last grid
point below the corresponding change point $\alpha$ or $\beta$
approaches it from the left, so these bounds are sharp. In particular

$$
\limsup_{m\to\infty}\frac{y-V}{V}=\frac{3\sqrt3}{4}-1.
$$

Every ratio in $[1,3\sqrt3/4]$ occurs as a subsequential limit of
$y/V$, by taking grid points approaching the corresponding position
in $[a,\alpha]$ from below.

## A window with only one prime error

Consider the fixed subinterval

$$
\frac23\le z\le\frac{11}{15}.
$$

It lies strictly inside the second portion for large $P$, so $y=V$
throughout. Suppose that for some unbounded sequence of blocks $P$
there is a **common** constant $C$ such that for every integer height
in those levels,

$$
|2E(y)-E(V)|=|E(V)|\le C m\sqrt{\log m}. \tag{2}
$$

Then with $T=7P/75$ and $\delta=1/50$, the following estimate holds
uniformly in the corresponding large blocks,

$$
|\theta(x)-x|\ll\sqrt x(\log x)^2
\quad\text{whenever}\quad |\log x-T|\le\delta T. \tag{3}
$$

To prove this, let $n=\lfloor x\rfloor$ and write $A_m$ for the
denominator at height $m$. Choose the first $m$ beyond a fixed
starting height with $V_m=\lfloor m^2/A_m\rfloor\ge n$. Take the
starting height large enough that $A_m$ is nondecreasing. Such a
crossing exists since $A_m\asymp(\log m)^3$. For large $n$ we have
$V_{m-1}<n$ and therefore

$$
\frac{(m-1)^2}{A_m}\le\frac{(m-1)^2}{A_{m-1}}<n\le\frac{m^2}{A_m}.
$$

It follows that $0\le V_m-n\le(2m-1)/A_m$ and
$\log m=\tfrac12\log n+O(\log\log n)$. In particular

$$
\frac{15L(m)}P=\frac{15\log x}{2P}
     +O\left(\frac{\log P}P\right).
$$

The main term ranges from $343/500$ to $357/500$, strictly inside
$[2/3,11/15]$. The crossing therefore lands in exactly the block and
subinterval covered by (2), even if $V_m$ drops at some level changes.

Each step of $E$ through $V_m$ costs at most $1+\log V_m$ by the
[increment estimate](analytic/FirstTheta.lean). Hence
$|E(n)-E(V_m)|\ll m/(\log m)^2$. Since
$m\sqrt{\log m}\asymp\sqrt n(\log n)^2$ and
$\theta(x)=\theta(n)$, (2) gives (3). This transfer uses the same
[first-crossing idea](analytic/NestCross.lean) as the global criterion.

The estimate in (3) also holds for $\psi$ under the same assumption.
Only primes through $\sqrt x$ can contribute extra powers, and their
extra contributions sum to at most $\sqrt x\log x$.

## Do the gaps between windows matter?

[The analytic argument](DIRECT-WINDOW.md) shows that (3) on this
unbounded sequence of windows already implies RH. In particular a
uniform [signed remainder bound](DIRECT.md) on the shaded bands
alone would suffice. The uniform estimate itself remains open.
