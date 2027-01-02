# How much can merging endpoints save?

Give each denominator $b$ a single error $x_b$, used every time that
denominator appears. Let its sign vary freely between denominators.
How large can the sum of absolute class totals become if
$|x_b|\le 1/\sqrt b$?

For the [merged coefficients](REPEAT.md), the answer **without the
common endpoint** has order $\sqrt A\log K$. Including that endpoint
leaves the order unchanged. Its own cost is only $O(\sqrt A)$.
Thus a logarithmic loss survives even when repeated denominators share exactly the same error.
The lower bound constructs artificial errors. It makes no claim about
the signs or sizes of the actual prime errors.

These asymptotic estimates are **paper proofs**. The links below
identify the Lean results used as inputs.

## The two costs

Keep the [endpoint notation](CLASS.md). Set $L=1+\lfloor\log m\rfloor$,
$K=5L-1$, $Q=15L=3(K+1)$, $U=2QR$ and $A=Qe$. We work at all
sufficiently large $m$. The [cutoff](analytic/ShiftLimit.lean) and
[first surviving pair](analytic/FrontInterval.lean) give

$$
R=\lfloor K^3/Q\rfloor,\qquad R<d<e\le 2R,\qquad Qe\le (Q+1)d.
$$

Hence $R\asymp K^2$ and $A\asymp QR\asymp K^3$. Write $\nu(u)=\nu_2(u)$.
For $Q\le b<A$ and for the common endpoint $A$, respectively, define

$$
D_{k,b}=2\sum_{u\mid b,\ \nu(u)=k}\kappa_u(-1)^{b/u+1},
\qquad
D_{k,A}=\sum_{1\le u\le U,\ \nu(u)=k}
\kappa_u(-1)^{\lfloor(A-1)/u\rfloor}.
$$

Here $\kappa_u$ is the [merged width coefficient](analytic/UpperWeights.lean).
For $B=A-1$ or $B=A$, put

$$
T(B)=\sup_{|x_b|\le 1/\sqrt b}
\sum_{k\ge0}\left|\sum_{b=Q}^B D_{k,b}x_b\right|,
\qquad P=\frac1{\sqrt A}\sum_{k\ge0}|D_{k,A}|.
$$

Only finitely many classes occur. By taking $x_A=0$, or taking only
$x_A$ nonzero, and then applying the triangle inequality for the upper
bound, we get

$$
\max\{T(A-1),P\}\le T(A)\le T(A-1)+P.
$$

We prove $T(A-1)\asymp\sqrt A\log K$ and $P=O(\sqrt A)$.

## How large are the band jumps?

Let $a_i$ denote the removal weight, $z_h$ the depth weight at cutoff
$K$, and $w_p$ the band weight. For odd $v$, the
[odd-part formula](analytic/FrontWeight.lean) gives

$$
a_{2^j v}=c_j\mu(v),\qquad c_0=1,\quad c_j=2^{j-1}\quad(j\ge1).
$$

Thus $|a_i|\le i$ and, by counting multiples of $2^j$,

$$
\sum_{1\le i\le X}|a_i|
\le\sum_{0\le j\le\log_2 X}2^j\lfloor X/2^j\rfloor
\le X(1+\log_2 X)\qquad(X\ge1).
$$

The [removal recurrence](analytic/OverlapDepth.lean) gives $z_h=0$
for $2\le h\le K$ and $z_h=-a_h$ for $K<h\le 2K+1$. In the second
range every proper divisor of $h$ is at most $K$, including when
$h=2K+1$.

Write $[\cdot]$ for an indicator and put

$$
J_p=[p>Q]w_{p-1}-[p<2Q]w_p\qquad(Q\le p\le 2Q).
$$

At $Q<p<2Q$ the [row formula](analytic/OverlapExpansion.lean) gives

$$
J_p=[3\mid p]z_{p/3}-3[4\mid p]z_{p/4}+2[5\mid p]z_{p/5},
$$

where absent terms are omitted. Each $h$ contributes at most
$6|z_h|$ across these jumps. At $p=Q,2Q$ the two single band weights
each cost at most $2\sum_{2\le h\le 2K+1}|z_h|$, since the largest
index in the last band is $\lfloor(2Q-1)/3\rfloor=2K+1$. Consequently

$$
\sum_{p=Q}^{2Q}|J_p|=O(K\log K).
$$

## Upper bounds

For a fixed $p$, the [dyadic formula](REPEAT.md) sends its interior
contributions only to $b=p2^t<A$. At that $b$ its contribution to
class $k=\nu(p)+i$ for $0\le i\le t$ is

$$
2J_p c_i\begin{cases}+1&i=t,\\-1&i<t.\end{cases}
$$

To see why the complete divisor sum applies here, a width $pn<A$
with $p>Q$ has $n<d$. Any missing $R<n<d$ has $a_n=0$ by the
[front pair definition](analytic/FrontPair.lean) and the
[depth window](analytic/ShiftFirst.lean). For $p=Q$ one can have
$n<e$. The correction at $Qd$ supplies $J_Qa_d$ since
$w_Q=a_{K+1}$ by the [first band identity](analytic/CombinedFirst.lean),
and the remaining missing indices below $e$ again have zero weight.
So for $b/p=2^t v$ with $v$ odd, each fixed $i$ sums over all odd
parts dividing $v$. Their Möbius weights add to zero unless $v=1$,
by expanding the product of $(1-1)$ over the primes dividing $v$.
The factor $(-1)^{b/(pn)+1}$ is positive exactly at $i=t$.

The sum of the $c_i$ through $t$ is $2^t$. Since the powers
$2^{t/2}$ form a geometric progression, allowing even the two
boundary origins $Q,2Q$ to be charged separately gives

$$
T(A-1)
\le 2\sum_{p=Q}^{2Q}\frac{|J_p|}{\sqrt p}
          \sum_{t\ge0,\ p2^t<A}2^{t/2}
\ll \sqrt A\sum_{p=Q}^{2Q}\frac{|J_p|}{p}
\ll \sqrt A\log K.
$$

At the common endpoint each width has just one sign. Expanding the
[width formula](analytic/UpperForm.lean) before combining equal
widths gives

$$
\sqrt A\,P\le\sum_{u\le U}|\kappa_u|
\le \left(\sum_{p=Q}^{2Q}|J_p|\right)
      \left(\sum_{i=1}^R |a_i|\right)
     +2|a_d a_{K+1}|\ll KR\log^2 K.
$$

The last term comes from the two corrections at $Qd$ and $Qe$.
We used $d\le2R$ and $|a_i|\le i$ there. Since $KR\asymp A$,
this gives the preliminary estimate $P=O(\sqrt A\log^2 K)$.

## A lower bound with one shared sign per denominator

The upper bound for the interior used absolute values of individual
coefficients. To prove a matching lower bound for $T(A-1)$ we must
respect the fact that several classes can use the same $x_b$.

Choose class signs $\varepsilon_k=(-1)^k$ and write
$G_b=\sum_k\varepsilon_k D_{k,b}$. Setting $x_b=\operatorname{sgn}(G_b)/\sqrt b$
gives

$$
T(A-1)\ge\sum_{b=Q}^{A-1}\frac{|G_b|}{\sqrt b},
$$

because the sum of absolute class totals dominates their sum with
the chosen class signs.

Take any $Q<p<2Q$ and choose the largest integer $t$ with
$b=p2^t<A$. Then $A/2\le b<A$, and $t\ge1$ for large $K$.
No other $p'$ in $[Q,2Q]$ has $b=p'2^{t'}$, since doubling $p$
exceeds $2Q$ and halving it falls below $Q$. In particular, distinct
interior $p$ give distinct $b$. The alternating class signs give

$$
G_b=2J_p(-1)^{\nu(p)}
\left((-1)^t c_t-\sum_{i=0}^{t-1}(-1)^i c_i\right).
$$

The parenthesis is $\big((-1)^t2^{t+1}-2\big)/3$, of magnitude at
least $2^{t-1}$. The [alternating test in Lean](analytic/RepeatWitness.lean)
proves this identity and inequality. Therefore

$$
\frac{|G_b|}{\sqrt b}\ge\frac{2^t|J_p|}{\sqrt b}
=\frac{\sqrt b\,|J_p|}{p}\ge\sqrt{A/2}\,\frac{|J_p|}{p}.
$$

It remains to exhibit enough interior $p$ with large jumps. For each
integer $0\le j\le\tfrac12\log_2 K$ put $Y=K/2^j$. Choose
squarefree $v\equiv1\pmod{30}$ in $(Y,5Y/4]$. There are at least
$Y/288$ such choices for all sufficiently large $K$, uniformly in $j$.
Indeed, the progression contains at least $Y/120-1$ integers.
Any excluded integer is divisible by $n^2$ for some
$7\le n\le\sqrt{5Y/4}$ coprime to $30$. For each such $n$ the
two congruences specify a single residue modulo $30n^2$, excluding
at most $Y/(120n^2)+1$ integers. Since
$\sum_{n\ge7}1/n^2\le\sum_{n\ge7}1/(n(n-1))=1/6$, at least
$Y/144-1-\sqrt{5Y/4}$ remain. This suffices since $Y\ge\sqrt K$.

Now put $h=2^j v$ and $p=4h$. We have $K<h\le5K/4$ and
$Q<p<2Q$. Neither 3 nor 5 divides $p$, so $J_p=-3z_h=3a_h$.
Squarefreeness gives $|a_h|=c_j$, and hence

$$
\frac{|J_p|}{p}\ge\frac{3\cdot2^{j-1}}{5K}=\frac{3}{10Y}.
$$

Different $j$ produce disjoint sets of $p$ because $\nu(p)=j+2$.
Each $j$ contributes at least $1/960$ to the sum of $|J_p|/p$.
The number of choices of $j$ grows as $\log K$. This proves
$T(A-1)\gg\sqrt A\log K$.

## The common endpoint has no logarithmic loss

We can improve $P$ by using a classical estimate on the Möbius
function. The proof of the interior estimate above needs no such
input. Write $M(y)=\sum_{i\le y}\mu(i)$ for the Mertens function.
[Lee and Leong, Theorem 1.1, equation (9)](https://arxiv.org/pdf/2208.06141#page=2)
give an unconditional explicit bound which implies

$$
|M(y)|\ll \frac{y}{(1+\log y)^2}\qquad(y\ge1).
$$

The exponential decay in $\sqrt{\log y}$ absorbs every fixed power
of $\log y$. Increase the constant on a bounded initial interval.
This input and the argument below are on paper.

First restrict to odd indices. Since $\mu(2v)=-\mu(v)$ for odd $v$
and $\mu(2v)=0$ for even $v$, we have

$$
M_{\rm odd}(y)=\sum_{v\le y,\ v\ \mathrm{odd}}\mu(v)
= M(y)+M_{\rm odd}(y/2)=\sum_{j\ge0}M(y/2^j).
$$

The weights with a given valuation have a signed sum. Group these
sums before taking absolute values and use $\sum_{i=0}^j c_i=2^j$.

$$
\begin{aligned}
\sum_{i\ge0}\left|\sum_{n\le X,\ \nu(n)=i}a_n\right|
&=\sum_{2^i\le X} c_i\, |M_{\rm odd}(X/2^i)|\\
&\le\sum_{2^j\le X}2^j |M(X/2^j)|\\
&\ll X\sum_{2^j\le X}\frac1{(1+\log(X/2^j))^2}\ll X.
\end{aligned}
$$

The last sum is bounded by reversing the index from $\lfloor\log_2 X\rfloor$
and comparing to a convergent series of inverse squares. Subtracting
two prefixes shows the same bound for any subinterval of $[1,X]$.

In particular, for **every interval** $I\subseteq[Q,2Q]$,

$$
\sum_{h\ge0}\left|\sum_{p\in I,\ \nu(p)=h}J_p\right|\ll K. \tag{1}
$$

For each of the three interior jump terms above, write $p=sn$ with
$s=3,4,5$ respectively. The relevant range for $n$ is an interval in
$(K,2K+1]$, $z_n=-a_n$, and the class is shifted by the fixed value
$\nu(s)$. The two individual boundary values $w_Q,w_{2Q-1}$ are
also $O(K)$. The row formula splits each into at most two signed
interval sums with multipliers $-1,2$. Apply the interval bound again.

Now set $H_k^*=\sum_{\nu(u)=k}\kappa_u$ for the raw width totals.
The band part of $H_k^*$ is the convolution in $k$ of the class sums
of $J_p$ and those of $a_i$ for $i\le R$, because
$\nu(pi)=\nu(p)+\nu(i)$. Its sum of magnitudes is bounded by the
product of the two sums of magnitudes. The two corrections have
combined absolute size at most $2|a_d a_{K+1}|=O(KR)$. Thus
$\sum_k|H_k^*|\ll KR$.

It remains to sum the interior coefficients **with their signs** for
each class. Fix the number of doublings $t$. Exactly the locations in
the interval $I_t=\{p\in[Q,2Q]:p2^t<A\}$ occur. The signed class
vector from this interval is the convolution of its jump class sums
with $2(-c_0,\ldots,-c_{t-1},c_t)$, with just $2c_0$ at $t=0$.
Its sum of absolute values is at most a constant times $K2^t$ by
(1). A nonempty $I_t$ requires $2^t<e$. Summing the geometric series
gives

$$
\sum_k\left|\sum_{b<A}D_{k,b}\right|\ll Ke\ll KR.
$$

Finally the [conservation identity](analytic/RepeatCost.lean)
$D_{k,A}=H_k^*-\sum_{b<A}D_{k,b}$ gives
$\sum_k|D_{k,A}|\ll KR\ll A$. Hence $P=O(\sqrt A)$ as claimed.
On the special levels in [the isolated class test](CLASS.md), the
single coefficient $768s^3$ shows that this order is attained.

## What this leaves open

Combining the bounds, $T(A-1)\asymp T(A)\asymp\sqrt A\log K$.
In fact $0\le T(A)-T(A-1)\le P=O(\sqrt A)$.
For the actual prime errors put $x_b=\theta(\lfloor m^2/b\rfloor)-\lfloor m^2/b\rfloor$.
Only denominators in

$$
\mathcal B=\{p2^t: Q\le p\le 2Q,\ t\ge0,\ p2^t<A\}
$$

can contribute to the interior. Put $D_{\rm in}=\max_{b\in\mathcal B}\sqrt b\,|x_b|$.
The two parts together give the sufficient estimate

$$
C(Y)\ll A |x_A| + \sqrt A\log K\,D_{\rm in}.
$$

Here $C(Y)$ is the [endpoint class cost](CLASS.md). Since
$A\asymp(\log m)^3$, the shared endpoint needs only
$|x_A|=O(m/\log m)$ in this test, the same order forced on the
special levels by the isolated width. The remaining logarithm belongs
to the interior. Even the exact worst case with one shared value per
denominator loses this factor, so treating the samples at different
denominators as arbitrary within one common bound cannot remove it.
The actual prime errors could have extra cancellation between distinct
denominators.
