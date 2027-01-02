# What happens when a divisor and its double meet again?

Every even multiple of 11 is a multiple of 22. If both divisors fit
under the cutoff, the weight of 11 is $-1$ and the weight of 22 is
$+1$. On the even columns their contributions cancel everywhere.

With cutoff 16 the second weight is missing. What remains is a
**whole family** at spacing 22. We already know how to bound that
family, including its sign, without assuming RH.

![At cutoff 16 the weights of 1, 3, 5 and 7 cancel against their doubles. The surviving even spacings are 22, 26 and 30.](figures/fold-strips.svg)

That observation works through every strip. [Lean proves](analytic/FoldMultiple.lean)
that we can pay for **all even columns together**. The earlier
[odd-row calculation](ROWS.md) discarded even prime-power rows.
These are different axes of the same product region. We can now
[keep both axes odd at once](#both-axes-odd).

The remaining signed bound is equivalent to RH. This work does not
invoke an unconditional RH theorem. The [growing sieve](FOLD-SIEVE.md)
shows how far we can take the same argument with many primes.

## Rows, columns and the target

Use [the selected endpoints](DIRECT.md#which-comparison) $V\le y$,
$L=1+\lfloor\log m\rfloor$, $D=\lceil m/\sqrt{\log m}\rceil$ and
$W=m\sqrt{\log m}$. For an endpoint $n$, the lattice points satisfy
$jk\le n$. Row $j$ carries the prime-power weight $\Lambda(j)$.
Column $k>D$ carries the truncated divisor weight $c_D(k)$.

Write $\gamma$ for Euler's constant. Recall the [signed tail](DIRECT.md)

$$
c_D(k)=\sum_{\substack{d\mid k\\d\le D}}\mu(d),\quad
F_n(k)=\psi(\lfloor n/k\rfloor)-n/k+1+\gamma,\quad
T(n,D)=\sum_{D<k\le n}c_D(k)F_n(k).
$$

Here $\psi(x)=\sum_{j\le x}\Lambda(j)$. The real quotient in $F_n$
retains its fractional part. The target is $|2T(y,D)-T(V,D)|=O(W)$.

## The first two strips

Set $h=D+1$. In $h\le k<2h$ only $k$ itself is missing from its full
divisor sum, so $c_D(k)=-\mu(k)$. In $2h\le k<3h$ the only possible
additional missing divisor is $k/2$. Hence

$$
c_D(k)=-\mu(k)-\mathbf 1_{2\mid k}\,\mu(\lfloor k/2\rfloor).
$$

The [second-strip proof](analytic/SharedStrip.lean) gives a complete
classification there.

| Column | Weight |
|---|---:|
| $k$ odd and squarefree | $-\mu(k)$ |
| $k=4r$ with $r$ odd and squarefree | $\mu(r)$ |
| Every other $k$ | $0$ |

In particular, if $r>D$ is odd and $2r<3h$, the coefficient at $2r$
vanishes. The same is true of **every** $2^a r$ with $a\ge1$.
For any prime $p$ and $p\nmid r$ the exact identity is

$$
c_D(p^a r)=c_D(r)-c_{\lfloor D/p\rfloor}(r)
=\sum_{\substack{d\mid r\\D/p<d\le D}}\mu(d),\qquad a\ge1.
$$

The sign of $\mu(pd)$ cancels $\mu(d)$ whenever both are present.
Any divisor containing $p^2$ contributes zero. This explains why
the exponent $a$ no longer appears.

## From a strip to all multiples

For any $q>1$ let $T_q$ be the part of $T$ on columns divisible by $q$.
The [complete block](DIRECT.md#complete-blocks-cost-at-most-a-logarithm-each)
at spacing $u$ is $B(n,u)=\sum_{1\le i\le n/u} F_n(ui)$, with
$|B(n,u)|\le1+\log n$. The whole calculation rests on

$$
\boxed{\quad T_q(n,D)=\sum_{d\le D}\mu(d)B(n,\operatorname{lcm}(d,q)),
\qquad |T_q(n,D)|\le D(1+\log n).\quad} \tag{1}
$$

To see this, extend the sum over $k$ down to 1. All columns from 2
through $D$ have zero coefficient, and $q$ excludes 1. On exchanging
the sums over $k$ and $d$, we need both $q\mid k$ and $d\mid k$.
These are exactly the multiples of their least common multiple.
The [Lean proof](analytic/FoldMultiple.lean) works even when $q$ is
composite, grows with $m$, or exceeds $n$.

For a prime $p$ the surviving spacings are especially simple.
The entries at $d$ and $pd$ merge, giving

$$
T_p(n,D)=\sum_{\substack{D/p<d\le D\\p\nmid d}}\mu(d)B(n,pd).
$$

At $p=2,D=16$ this reads $-B(n,22)-B(n,26)+B(n,30)$ as illustrated.
For our actual endpoints, (1) gives
$|2T_2(y,D)-T_2(V,D)|\le 3D(1+\log y)=O(W)$.
The [size comparison on paper](FOLD-SIEVE.md#how-large-is-the-even-part-before-cancellation)
shows that the sum of the individual magnitudes on those same even
columns is at least a constant times $y/\log^2 y$ eventually. Thus a
substantial cancellation is proved on this part of the sum.

## Both axes odd

Subtracting $T_2$ leaves the odd-column tail $T_o$. To remove the area
again, the corrections themselves must preserve the odd support. Count
odd multiples of an odd $d$ using

$$
P_d(t)=\lfloor t/d\rfloor-\lfloor t/(2d)\rfloor.
$$

Put $H=2D+1$ and let $C_o(t)=\sum_{D<k\le t,\ k\ \mathrm{odd}}c_D(k)$.
The two new spacings are $H$ and $3H$. Define

$$
\begin{aligned}
s&=\sum_{\substack{d\le D\\d\ \mathrm{odd}}}\frac{\mu(d)}d,\qquad
z=\sum_{\substack{d\le D\\d\ \mathrm{odd}}}\frac{\mu(d)}d\log(H/d)-2,\\
a&=H(s+z/\log 3),\qquad b=-3Hz/\log 3,\\
G_D(t)&=C_o(t)-aP_H(t)-bP_{3H}(t).
\end{aligned}
$$

The [two-strip identity](analytic/FoldJumps.lean) is now particularly
short. At every integer $0\le t<3h$,

$$
G_D(t)=-\sum_{\substack{D<k\le t\\k\ \mathrm{odd}}}\mu(k)
        -a\,\mathbf 1_{t\ge H}. \tag{2}
$$

Both strips use the same running sum of odd Möbius values. The single
known step occurs at $H=2h-1$. At every even position, however far out,
$G_D(t)=G_D(t-1)$.

Write $J(n)=\lfloor n/h\rfloor$. The [result in Lean](analytic/FoldCriterion.lean)
is

$$
R_o(n)=\sum_{\substack{L<j\le J(n)\\j\ \mathrm{odd}}}
   \Lambda(j)G_D(\lfloor n/j\rfloor),\qquad
\boxed{|2R_o(y)-R_o(V)|=O(W)\ \Longleftrightarrow\ \mathrm{RH}.}
$$

The earlier row cutoff is unchanged. At large heights
$J(y)\le m/(\log m)^{5/2}$. The new weights change only on odd
columns, and only odd prime powers above the level remain as rows.

## Why the new area fits

For integer $t\ge1$ the prefix is
$C_o(t)=\sum_{d\le D,\ d\ \mathrm{odd}}\mu(d)P_d(t)-1$.
Rounding costs at most two units per divisor. At $t=D$ the left side
vanishes, giving $|s|\le6$. Similarly the reciprocal sum uses
$H_{\lfloor n/d\rfloor}-H_{\lfloor n/(2d)\rfloor}/2$, with $H_i$ here
denoting a harmonic number. Applying the [harmonic estimate](analytic/RowMoment.lean)
twice gives, for $n\ge2D$,

$$
\sum_{\substack{D<k\le n\\k\ \mathrm{odd}}} c_D(k)n/k
=\frac n2\left(s(\log(2n/H)+\gamma)+z\right)+E,\qquad |E|\le 2D.
$$

At $n=2D$ the strip coefficients have magnitude at most one. Using
that endpoint bounds $|z|\le30$. Subtracting $(1+\gamma)C_o(n)$
gives the [odd area](analytic/FoldMoment.lean) to within $8(D+1)$ of
$\frac n2(s(\log(2n/H)-1)+z)$.

On the prime side the exact sum against $P_d$ for either spacing is

$$
\sum_{j\le J(n)}\Lambda(j)P_d(\lfloor n/j\rfloor)=
\log(\lfloor n/d\rfloor!)-\log(\lfloor n/(2d)\rfloor!).
$$

For $n\ge 2d$ this differs from
$\frac n{2d}(\log(2n/d)-1)$ by at most $8+2\log n$.
[The coefficients](analytic/FoldSpacing.lean) match the main term
of the area because $a/H+b/(3H)=s$ and $-b\log(3)/(3H)=z$.
They satisfy $|a|+|b|\le492(D+1)$, and
[the corrected weight](analytic/FoldCentre.lean) satisfies
$|G_D(t)|\le986(D+1)$.

This last bound pays for the first $L$ rows and every even prime power.
Combining the estimates, [Lean proves](analytic/FoldCost.lean) for
$n\ge6H$ that

$$
|T(n,D)-R_o(n)|\le(D+1)(4000+1986\log n+5916L).
$$

These constants need not be sharp. Both endpoints eventually exceed
$6H$, and the displayed cost is $O(W)$ at each. Applying the
[previous equivalence](analytic/DirectCriterion.lean) proves the new one.

## Numerical checks

Each entry below combines the endpoints as twice the reading at $y$
minus the one at $V$. The middle columns restrict the original tail.
The last column uses the new corrections and the retained odd rows.

| $m$ | Original tail | Even columns | Odd columns | Columns coprime to 6 | Both axes odd |
|---:|---:|---:|---:|---:|---:|
| 69,694,507 | −22,571.527 | −4,406.653 | −18,164.874 | −23,893.671 | −3,157.143 |
| 87,931,248 | −23,071.216 | −15,395.326 | −7,675.890 | −9,630.912 | −7,168.815 |
| 178,490,000 | −203,792.069 | −9,137.774 | −194,654.295 | −186,454.874 | −194,565.723 |

Removing a progression can increase the magnitude. At the first height,
excluding multiples of 3 as well as 2 takes the magnitude from roughly
18,165 to 23,894. The bound controls the size of the change. It does
not imply a monotone improvement.

[The first scan](fold_scan.cpp) computes the three LCM sums at
$q=2,3,6$ and collects equal spacings separately. For 6, a
spacing $2d$ from the even-column calculation is replaced by
$\operatorname{lcm}(2d,3)$. Here $d$ is odd and $D/2<d\le D$.
Two such spacings cannot merge, since a collision would require a
ratio of three. Thus the numbers of surviving spacings at 2 and 6
agree in [the output](fold-scan.csv).

[The second scan](fold_odd.cpp) computes the odd-column prefixes
by splitting the region of odd products. It compares the corrected
all-row sum to the separate odd area and factorial expressions.
All four [numerical residuals](fold_odd.csv) have magnitude below
$0.000002$. This is a floating-point cross-check.

From the repository root, run the following with GCC and Python 3.10
or later. The [column checker](fold_checks.py) tests 27 moduli at
6,144 small cases and draws the figure. The [odd-axis checker](fold_odd_checks.py)
tests those same cases by direct enumeration, including both strips.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv fold_scan.cpp -o /tmp/fold-scan
/tmp/fold-scan < direct-scan.csv > /tmp/fold-scan.csv
python3 fold_checks.py /tmp/fold-scan.csv --scanner /tmp/fold-scan
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv fold_odd.cpp -o /tmp/fold-odd
/tmp/fold-odd < /tmp/fold-scan.csv > /tmp/fold_odd.csv
python3 fold_odd_checks.py /tmp/fold_odd.csv --scanner /tmp/fold-odd
```

## The next question

For odd $k$ the next possible omitted divisor after $k$ is $k/3$.
It first appears when $k$ reaches $3(D+1)$ and $3$ divides $k$.
This suggests testing whether the extra copy can be combined with
the two-strip formula while preserving the small prime-power range.
The general [sieve estimate](FOLD-SIEVE.md) identifies the obstacle to
iterating such a procedure. Each extra prime can double the upper
bound when all intersecting progressions are charged separately.
Can we instead bound their signed sum at a growing number of primes
with the original cutoff?
