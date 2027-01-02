# How much cancellation between intervals would suffice?

The [shell formula](NEST.md) groups intervals by the number of
doublings and by the exponent of two in the starting denominator.
A signed estimate at each depth would remove the last logarithm in
the [previous bound](REPEAT-BOUNDS.md). We give a concrete sufficient
condition using differences between nearby intervals. We also explain
why even one uniform pointwise estimate can be as demanding as a global
prime error estimate.

These are **conditional estimates on paper**. The linked Lean results
prove the finite inequalities and the reduction to class boundedness.
The estimates on the actual errors remain open.

## The signed test

Use $E(n)=\theta(n)-n$ or $E(n)=\psi(n)-n$ and
$x_b=E(\lfloor m^2/b\rfloor)$. Write $S=m(\log m)^2$,
$Q=15(1+\lfloor\log m\rfloor)$, $K=Q/3-1$ and $A=Qe$ with
$e\asymp K^2$ as in the [class calculation](CLASS.md).
For the band jumps $J_p$ and shells at depth $\ell$, put

$$
\begin{aligned}
\Delta_{p,\ell}
 &= x_{\min(p2^\ell,A)}-x_{\min(p2^{\ell+1},A)},\\
Z_{h,\ell}
 &=\sum_{Q\le p\le 2Q,\ \nu_2(p)=h}J_p\Delta_{p,\ell},\\
H_\ell&=\frac{m\sqrt{\log m}}{\sqrt{Q\,2^\ell}}.
\end{aligned}
$$

All shells vanish for $\ell\ge D=\lceil\log_2 e\rceil$. Let $R_j$
be the sum of absolute class readings keeping the common term and
all depths from $j$ onward together, as in
[the terminal formula](analytic/NestTerminal.lean). For a cut
$0\le j\le D$ a sufficient test is

$$
R_j\ll S,\qquad
\sum_h|Z_{h,\ell}|\ll K H_\ell\qquad(0\le\ell<j). \tag{1}
$$

All constants must be uniform in height and depth. Indeed take
$B=C K m\sqrt{\log m/Q}$ with $C$ the constant in the second bound.
The [geometric estimate](analytic/NestBlock.lean) bounds the earlier
depths by

$$
8B\sqrt{2^j}\ll K m\sqrt{e\log m/Q}\ll S.
$$

This proves the desired class bound by the
[cut inequality](analytic/NestTerminal.lean) and the
[prime-power equivalence](analytic/NestPowers.lean). The Lean criterion
also allows a different $B$ whenever the combined cost fits the budget.

When $j=D$ the terminal term is $|x_A|\sum_k|H_k^*|$, where $H_k^*$
is the raw coefficient total in class $k$. The
[raw total estimate](REPEAT-BOUNDS.md#the-common-endpoint-has-no-logarithmic-loss)
gives $\sum_k|H_k^*|\ll KR\ll A$ with $R$ the old row cutoff.
Thus $|x_A|\ll m/\log m$ suffices for $R_D\ll S$.
A smaller cut keeps the cancellation with the deepest shells visible.

## A comparison between nearby intervals

Here is one way to meet the second condition in (1). Set
$M_h=1+\log(2Q/2^h)$ for $0\le h\le\lfloor\log_2(2Q)\rfloor$.
At each earlier depth suppose

1. $|\Delta_{p,\ell}|\ll H_\ell$ for every $Q\le p\le2Q$.
2. For $Q<p,q<2Q$ with $\nu_2(p)=\nu_2(q)=h$ and
   $|p-q|\le Q/M_h^4$, suppose
   $|\Delta_{p,\ell}-\Delta_{q,\ell}|\ll H_\ell/M_h^2$.

The gain comes from keeping the signs of the jumps on short intervals.
For any interval $B$ inside $(Q,2Q)$ we have

$$
\sum_{Q<p<2Q,\ \nu_2(p)=h}|J_p|\ll K,\qquad
\left|\sum_{p\in B,\ \nu_2(p)=h}J_p\right|\ll K/M_h^6. \tag{2}
$$

To verify (2), use the [three jump terms](REPEAT-BOUNDS.md#how-large-are-the-band-jumps)
at $p=sn$ with $s=3,4,5$. Each contributing $n$ lies in $(K,2K+1]$,
where its depth weight equals $-a_n$. Fixing $h$ forces
$n=2^i v$, with $i=h-\nu_2(s)\ge0$ and $v$ odd. If $i<0$ the term
is absent. The weight is $a_n=c_i\mu(v)$, $c_i\le2^i$.
The odd variables run through an interval at scale $2Q/2^h$, with
absolute comparison constants, since $s$ takes only three values.
Counting all of them gives the first bound.

For the second bound, the Mertens function
$M(y)=\sum_{n\le y}\mu(n)$ satisfies $|M(y)|\ll y/(1+\log y)^6$
for $y\ge1$ by
[Lee and Leong, Theorem 1.1, equation (9)](https://arxiv.org/pdf/2208.06141#page=2).
Their exponential decay absorbs any fixed power of the logarithm.
The odd sum $M_{\rm odd}(y)=\sum_{v\le y,\ v\ {\rm odd}}\mu(v)$
equals $\sum_{a\ge0}M(y/2^a)$, by separating even and odd indices.
For $2^a\le\sqrt y$ the logarithm in the denominator is comparable
to $1+\log y$. The remaining terms sum in absolute value to
$O(\sqrt y)$ by the trivial bound. Hence the same sixth-power estimate
holds for $M_{\rm odd}$. Subtract two prefixes and multiply by $c_i$
to obtain (2), increasing the constant at bounded scales.

Partition $(Q,2Q)$ into $\lceil M_h^4\rceil$ intervals of equal
length for each $h$. For each occupied cell $B$ choose one of its
shell values as reference $c_B$. The [block inequality](analytic/NestBlock.lean)
bounds the interior part of $|Z_{h,\ell}|$ by

$$
\sum_B \left|\sum_{p\in B,\ \nu_2(p)=h}J_p\right||c_B|
+\sum_{Q<p<2Q,\ \nu_2(p)=h}|J_p|\,
    |\Delta_{p,\ell}-c_{B(p)}|
\ll \frac{K H_\ell}{M_h^2}.
$$

The first term uses $O(M_h^4)$ cells and the signed estimate in (2).
The second uses the comparison within each cell and the absolute
estimate. Summing over $h$ costs a bounded factor since reversing
$h$ gives a convergent sum of inverse squares. The two boundary jumps
$J_Q,J_{2Q}$ are each [bounded by a constant times $K$](REPEAT-BOUNDS.md#the-common-endpoint-has-no-logarithmic-loss).
This proves the second part of (1). In practice one can work directly
with the summed block inequality, using any reference values and
charging the two boundary contributions separately.

## Why uniform pointwise tests are expensive

For either choice of $E$, the following estimates are equivalent
when each is required for **every sufficiently large** argument.

* $|E(n)|\ll\sqrt{n\log n}$.
* $|x_A|\ll m/\log m$.
* $|\Delta_{Q,0}|\ll H_0$.

The first gives the other two by substitution. To see the reverse,
use a nondecreasing denominator $b_m$ equal to $A$ or $Q$. The
[monotonicity proof](NEST-CONVERSE.md#recover-the-error-at-every-integer)
applies to both. Put $y_m=\lfloor m^2/b_m\rfloor$ and take the first
upward crossing of a large integer $n$. Then
$0\le y_m-n\le 2m/b_m+1$, $n\sim m^2/b_m$ and
$\log n\asymp\log m$. Each step of $E$ costs at most $1+\log y_m$
through this range because at most one prime or prime power is added.

For $b_m=A\asymp(\log m)^3$, the transfer from $y_m$ to $n$ costs
$O(m/\log m)$, giving the first estimate. For $b_m=Q\asymp\log m$,
the shell is exactly $E(y_m)-E(\lfloor y_m/2\rfloor)$.
Moving both arguments to $n,\lfloor n/2\rfloor$ costs $O(m)$.
Since $H_0\asymp m\asymp\sqrt{n\log n}$, the resulting bound on
$|E(n)-E(\lfloor n/2\rfloor)|$ telescopes to the first estimate by
summing the geometric series with ratio $1/\sqrt2$.

The location $Q$ can have zero jump. Even the signed estimate in
(1) at depth zero entails the same global bound if imposed at every
large height. The [isolated jump](NEST-CONVERSE.md#compute-the-jump)
at $p=P$ or $3P/2$ has $|J_p|\asymp K$ and no other nonzero jump
with its valuation. Hence (1) gives $|\Delta_{p,0}|\ll H_0$. The same
crossing argument applies because $p$ is nondecreasing and $p\asymp Q$.

The [one-class argument](NEST-CONVERSE.md) shows that the global
estimate is necessary even for the original combined class bound.
It implies RH by the [prime](analytic/FirstTheta.lean) or
[prime-power](analytic/VonKoch.lean) criterion. None of these
implications establishes the required estimates for actual primes.
