# One class at every large height

**The proposed uniform class bound would imply the Riemann hypothesis.**
The [previous isolated class](CLASS.md) tested a sparse set of levels.
At every sufficiently large height there is a class containing exactly
one width with nonzero coefficient. Sometimes the width lies below the
common denominator. In that case its reading involves two prime errors,
with a factor of two on the one at the larger argument. This factor
lets us recover a bound at every integer.

[Lean verifies the conditional implications](analytic/NestConverse.lean).
The uniform class bound remains open. No unconditional RH theorem is used.

![At the first scan the selected width exceeds the common denominator. At level 30 it falls below, producing a second term.](figures/nest-class.svg)

## Statement

Use the [class notation](CLASS.md) with $N=m^2$, $S=m(\log m)^2$,
$E(n)=\theta(n)-n$ and $V=\lfloor N/A\rfloor$. Let $C(H)$ be the sum
of the magnitudes of signed class totals over half-periods, and $C(Y)$ the
corresponding [endpoint cost](analytic/ClassBound.lean). We prove

$$
C(H)=O(S)\quad\Longleftrightarrow\quad C(Y)=O(S)
\quad\Longrightarrow\quad
|E(n)|\ll\sqrt{n\log n}\quad(n\ge 2)
\quad\Longrightarrow\quad\mathrm{RH}.
$$

The first equivalence is `class_bounded_iff`. The last implication follows
from [the prime error criterion](analytic/FirstTheta.lean), since the
displayed error fits inside the allowance $\sqrt n(\log n)^2$ after a
constant adjustment. The [prime-power version](analytic/NestPowers.lean)
of the class bound therefore has the same consequence.

We will show a sharper statement. The contribution of **one specified
class** to $C(Y)$ is $O(S)$ at every sufficiently large $m$ if and only
if the displayed estimate for $E$ holds at all integers $n\ge2$.
Sufficiency for the sum of *all* classes is a separate question.

The precise formal statement `nest_one_iff` uses the weight
$(\log m)^3$ in place of the comparable absolute coefficient.
The exact coefficient and the comparison are derived below.
The full class implications are `nest_class_RH` and `nest_psi_RH`.
For the selected reading alone, [a larger allowance gives an equivalence
to RH](#which-allowance-is-equivalent-to-rh).

## Pick one jump and one row

Work throughout at sufficiently large integer $m$. Write
$L=1+\lfloor\log m\rfloor$, $K=5L-1$, $Q=15L=3(K+1)$. The
[eventual cutoff](analytic/ShiftLimit.lean) and
[first two surviving indices](analytic/FrontInterval.lean) give

$$
R=\lfloor K^3/Q\rfloor,\qquad
R<d<e\le R+L/4,\qquad A=Qe,\qquad U=2QR.
$$

In particular $R\asymp L^2$, $e/R\to1$ and $A\asymp L^3$.
Let $P=2^r$ be the unique power of two in $(Q,2Q)$ and
$I=2^t$ the largest power of two at most $R$. The divisibility
$15\mid Q$ excludes equality at both band boundaries and at $3P/4$.
Choose the band location $p$, then the width $u$ and class $k$, by

$$
p=\begin{cases}
P & Q<3P/4,\\
3P/2 & Q>3P/4,
\end{cases}
\qquad u=pI,\qquad k=\nu_2(p)+t.
$$

Both choices give $4Q/3<p<2Q$. Since $R/2<I\le R$, eventually

$$
A/2 < 2QR/3 < u \le U.
$$

This choice keeps the row index inside the old cutoff, even when
the largest power of two below $U$ would require a row beyond $R$.

## Compute the jump

Extend the band weights $w_q$ by zero outside $Q\le q<2Q$ and set
$J_q=w_{q-1}-w_q$. Write $a_i$ for the removal weight and $z_i$ for
the depth weight at cutoff $K$. At interior locations the
[band calculation](REPEAT-BOUNDS.md#how-large-are-the-band-jumps) gives

$$
J_q=[3\mid q]z_{q/3}-3[4\mid q]z_{q/4}+2[5\mid q]z_{q/5}.
$$

Omit terms with false indicators. We have $z_i=0$ for $2\le i\le K$
and $z_i=-a_i$ for $K<i\le2K+1$. For $s\ge1$ and odd $v$ the
[odd-part formula](analytic/FrontWeight.lean) gives
$a_{2^s v}=2^{s-1}\mu(v)$.

* If $Q<3P/4$, then $K<P/4<2K+2$. Only the multiple of four
  contributes at $P$, so $J_p=3a_{P/4}=3P/8$.
* If $Q>3P/4$, then $P/4\le K$ and $J_P=0$. Now
  $K<3P/8<P/2<2K+2$. The jump at $3P/2$ receives contributions
  from the multiples of three and four. They give
  $J_p=-a_{P/2}+3a_{3P/8}=-P/4-3P/16=-7P/16$.

In the first case the only multiple of $2^{\nu_2(p)}$ in $[Q,2Q]$
is $P$. In the second the multiples are $P$ and $3P/2$.
Thus in [both cases](analytic/NestSelect.lean) **$p$ is the only location with nonzero jump
and valuation at least $\nu_2(p)$**.

## Why the class has no other term

In the [width expansion](analytic/UpperForm.lean), a pair $(q,i)$
contributes $J_q a_i$ at width $qi$ for $Q\le q\le 2Q$ and
$1\le i\le R$. The two corrections occur at $Qd$ and $Qe$.
Since $R<2I$, we have $\nu_2(i)\le t$. To reach class $k$ a nonzero
term must therefore use $q=p$, and then $\nu_2(i)=t$ forces $i=I$.

The corrections cannot enter this class. Their odd parts are at least
15, so the powers of two dividing them are at most $U/15$. Yet
$2^k\ge u/3>2QR/9>U/15$. The [isolation proof](analytic/NestIsolate.lean) leaves one
nonzero coefficient. Its exact value is

$$
\kappa_u=J_p I/2=
\begin{cases}
3u/16 & Q<3P/4,\\
-7u/48 & Q>3P/4.
\end{cases}
\qquad |\kappa_u|\asymp QR\asymp (\log m)^3.
$$

For example, at both [scanned heights](CLASS.md#why-the-two-examples-look-small)
we have $P=512$, $I=256$, $p=512$, so $k=17$, $u=131072$ and
$\kappa_u=24576$. A different case occurs at $L=30$. Here
$Q=450$, $R=7350$, $e=7352$, $p=768$ and $I=4096$.
Class 20 has $u=3145728<A=3308400$ and $\kappa_u=-458752$.
Take $m=2^{42}$ in that level. Then $V=5{,}846{,}576{,}325{,}061{,}681{,}415$
and $y_m=6{,}148{,}914{,}691{,}236{,}517{,}205$.
The interval $(V,y_m]$ has about $5.17\%$ of the length of $(0,V]$.
These are exact endpoint calculations. The prime sums at this height
were not part of the scan.

## Recover the error at every integer

Set $b_m=\min(u,A)$ and $y_m=\lfloor m^2/b_m\rfloor$. Since $2u>A$,
the [quotient formula](analytic/ClassQuotient.lean) gives the same
expression in both cases. The signed class reading is exactly

$$
\kappa_u\big(2E(y_m)-E(V)\big).
$$

For $u\ge A$, $y_m=V$, so this reduces to $\kappa_u E(V)$.
If this class alone costs $O(S)$, then uniformly for all large $m$,

$$
|E(y_m)|\le \tfrac12|E(V)|+O(m/\log m),\qquad V\le y_m. \tag{1}
$$

The [height calculation](analytic/NestHeight.lean) and `nest_width_mono` show that the denominators $b_m$ are eventually nondecreasing. Indeed, as $Q$
increases the choice of $p$ goes from $P$ to $3P/2$ and then to
$2P$ in the next band. The function $(5L-1)^3/(15L)$ increases with
$L\ge1$, so $R$ and $I$ are nondecreasing. Also $e$ is eventually the
second index after $R$ with $a_i\ne0$ in a fixed sequence. This follows
from $e\le2R$ and the [depth identity](analytic/ShiftFirst.lean)
at cutoff $R$. Thus $e$ is nondecreasing too, and so are $u$, $A$ and
their minimum.

The sequence $y_m$ may fall when a denominator changes. The
[first-crossing proof](analytic/NestCross.lean) accommodates such drops. For a large
integer $n$, choose the **first** $m$ beyond a fixed starting height
with $y_m\ge n$. This exists because $b_m\asymp(\log m)^3$.
We have $y_{m-1}<n$ and

$$
0\le y_m-n\le y_m-y_{m-1}
\le \frac{2m-1}{b_m}+1.
$$

Consequently $n\sim m^2/b_m$, $\log n\asymp\log m$ and
$m/\log m\asymp\sqrt{n\log n}$. The [increment bound](analytic/FirstTheta.lean)
$|E(j)-E(j-1)|\le1+\log j$ gives

$$
|E(y_m)-E(n)|\ll (m/b_m+1)\log m\ll m/\log m.
$$

Write $F(n)=\max_{0\le v\le n}|E(v)|$. Even if $V>n$, it is at most
$y_m$, so the same increment estimate bounds $|E(V)|$ by
$F(n)+O(m/\log m)$. Substitution in (1) yields

$$
|E(n)|\le\tfrac12 F(n)+C\sqrt{n\log n}.
$$

Increase $C$ for the finite initial range $n\ge2$. Taking the maximum
through $n$, and absorbing $|E(0)|,|E(1)|$ in the constant, gives
$F(n)\ll\sqrt{n\log n}$.

Conversely, the global error estimate gives
$|E(y_m)|+|E(V)|\ll m/\log m$ since both arguments have order
$m^2/(\log m)^3$.
Multiplying by $|\kappa_u|$ proves the claimed equivalence for the
selected class.

## Which allowance is equivalent to RH?

The same two endpoints give a direct target without the class
coefficient. [`nest_comparison_iff_RH`](analytic/NestSharp.lean) proves

$$
\mathrm{RH}\quad\Longleftrightarrow\quad
\exists C\ge0,\ \forall m\text{ sufficiently large},\quad
|2E(y_m)-E(V)|\le C m\sqrt{\log m}.
$$

Here $d,e$ are the actual first surviving pair and both arguments
depend on $m$. Under RH the [integer prime error criterion](analytic/FirstTheta.lean)
bounds $|E(n)|$ by a constant times $\sqrt n(\log n)^2$.
Both samples have size comparable to $m^2/(\log m)^3$, so each
error is $O(m\sqrt{\log m})$.

Conversely, at the first crossing of $n$, the allowance
$m\sqrt{\log m}$ is comparable to $\sqrt n(\log n)^2$.
The overshoot error above still fits. The same maximum argument now
gives $|E(n)|=O(\sqrt n(\log n)^2)$ and hence RH. In Lean the
transfer lemma allows a nondecreasing multiplier $g\ge1$.
We use $g(m)=1$ for the original class budget and
$g(m)=1+(\log m)^{3/2}$ for this equivalence.

This leaves a precise geometric question. Can we bound the selected
comparison directly at this larger allowance, without assuming a
global prime error estimate or taking absolute values over all the
classes? The equivalence alone gives no such bound.

## What this means for the terminal depths

In the [shell expansion](NEST.md), a nonzero contribution to class
$k$ at depth $\ell$ needs a jump with valuation at least $k-\ell$.
All nonzero jumps have valuation at most $\nu_2(p)=k-t$.
Thus **every depth below $t$ vanishes in this class**. Any terminal
sum beginning at $j\le t=\lfloor\log_2 R\rfloor$ retains its entire
reading, including the common endpoint. Since $2^t\le R<e\le2R<2^{t+2}$,
the choice $j=t$ leaves at most **two** possible depths. This uses
`nest_keep_class` and [`nest_terminal_RH`](analytic/NestConverse.lean).
The [numerical table](NEST.md#what-the-two-scans-show) includes
all three cuts $6,7,8$ at the two examples, where $t=8$.

Bounding that terminal class cost by $O(S)$ at all large heights would
already give the $O(\sqrt{n\log n})$ estimate. The extension of this
terminal argument to prime powers is on paper. It uses the identical
quotient expansion and increment bound for $E(n)=\psi(n)-n$. The [signed sufficient test](NEST-BOUNDS.md) separates the costs,
but controlling a single class uniformly already poses a substantial
analytic problem.

## Can the geometry supply the bound?

The [direct calculation](DIRECT.md) bounds complete blocks and
leaves a signed sum over much smaller prime-power arguments.
The [two runs of distinct endpoints](DIRECT-LEVELS.md) explain why
a large part of the question concerns a single prime error.
