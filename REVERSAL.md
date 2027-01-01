# Which rows matter at the first reversal?

When we slide the weights of the [relocated first group](MIX.md)
along the quotient axis, a nonzero sum must eventually change sign.
**Can we bound how far it travels before that happens?** The change
at the reversal covers the starting magnitude and any overshoot.
We want one constant times $S=m(\log m)^2$ to cover that change
at all sufficiently large square heights $N=m^2$.

We can now control the cost of **every single step on the first
$m$ rows**, even after taking an absolute value on each row.
[Lean proves](analytic/ReversalTail.lean) that this cost divided
by $S$ tends to zero uniformly in the position of the weights.
The same holds on a growing range beyond $m$.

The estimate applies to the step that crosses zero however late
it comes. It also lets us remove those rows from the entire change
if the reversal comes sufficiently early. A uniform bound for the
whole signed change remains open.

![In the two examples the rows through m account for 8.3% and 7.8% of the absolute cost by band in the last step.](figures/reversal-rows.svg)

## What the scans measure

Each integer row $j$ contributes $\log j-1$ if $j$ is prime and $-1$
otherwise, before applying the weights. Rows with the same quotient
$t=\lfloor m^2/j\rfloor$ form a band. The final unit step moves
every row in that band across the same boundary. Sum the row errors
in each band, multiply by its change in weight, then add the magnitudes
of the results. This is the *absolute band cost*.

| Quantity | $m=69{,}694{,}507$ | $m=87{,}931{,}248$ |
|---|---:|---:|
| First opposite sign | Shift 3 | Shift 1 |
| Signed change from the start | +0.711% | −0.648% |
| Cost with one absolute value per crossed strip | 25.139% | 14.421% |
| Signed last step | +0.669% | −0.648% |
| Absolute band cost of the last step | 14.356% | 14.421% |
| Portion from $j\le m$ | 1.191% | 1.125% |
| Portion from $j>m$ | 13.164% | 13.295% |

Every percentage in the table uses $S$ as the denominator. The upper
bars in the figure divide by the absolute band cost of the last step
instead. In the lower chart, range $i$ contains the boundaries
$2^i Qe<y\le2^{i+1}Qe$. The last pair combines all ranges from
$i=14$ onward.

In a unit step each crossed strip is a single band. Over several
steps a strip can contain several bands, and one row can enter
several strips. This explains why the two cost measures agree
in the second example. All entries are [finite calculations](reversal-examples.csv).
The asymptotic proof below uses a conservative size condition that
neither example meets.

## Separating the overshoot from the wait

Use the [same parameters](MIX.md#one-coefficient-for-each-row) as before.
Write $L=1+\lfloor\log m\rfloor$, $K=5L-1$, $Q=15L$,
$R=\lfloor\min(K^3,\lfloor\sqrt{Km}\rfloor)/Q\rfloor$.
The first two surviving copies after $R$ are $d<e$. We work
where $R\ge1$, $e\le2R$ and $Qe\le(Q+1)d$,
[as holds eventually](analytic/FrontInterval.lean).

Let $W$ be the combined weight, $J(y)=W(y)-W(y-1)$ its jump,
$E(j)=\theta(j)-j$ the prime log error and
$\Delta E_j=E(j)-E(j-1)$. We keep the original row domain
$1\le j\le V=\lfloor N/(Qe)\rfloor$ fixed. Define

$$
T(x)=\sum_{j=1}^{V}W(\lfloor N/j\rfloor+x)\,\Delta E_j,\qquad
D(x)=T(x)-T(0).
$$

At the first strictly opposite sign $x=x_{\ast}$, the previous sum
still has the starting sign or is zero. Thus [Lean checks](analytic/ReversalJump.lean)

$$
\begin{aligned}
|D(x)| &= |T(0)|+|T(x)|,\\
|T(x)| &= |T(x)-T(x-1)|-|T(x-1)|.
\end{aligned}
$$

The second equality measures the overshoot using just the last step
and its starting value. If $T(0)=0$ we take $x_{\ast}=0$ and there
is nothing to estimate.

## Why the first $m$ rows are affordable

The combined weight is a sum of differences between block patterns
$P_u(t)=\lfloor t/u\rfloor\bmod 2$. A width $u$ changes only at
multiples of $u$. For the step from $x-1$ to $x$, a row can therefore
contribute to that pattern only when $u\mid\lfloor N/j\rfloor+x$.

### Count returns to a residue

For every positive $u$ with $u^5\le m$ and every nonnegative integer
$x$, the [counting theorem](analytic/ReversalCount.lean) gives

$$
\boxed{
\#\{1\le j\le m\mid u\ \text{divides}\ (\lfloor m^2/j\rfloor+x)\}
\le \frac{21m}{u}(1+\log u).
}
$$

Here is the key geometric point. Mark every matching row. For each
marked row with another mark ahead, look at the distance $h$ to the
**next** mark. At a fixed distance $h$, the starting rows are at least
$h$ apart. Their integer quotient drops

$$
q_h(j)=\lfloor m^2/j\rfloor-\lfloor m^2/(j+h)\rfloor
$$

are positive multiples of $u$ because both rows hit the same residue
and $j+h\le m$. The shift $x$ has disappeared. The drops differ by
at most one from the smooth decreasing function

$$
F_h(j)=\frac{m^2 h}{j(j+h)}.
$$

Suppose $u\ge4$. The allowed drops cannot increase with $j$. Consider
a run of equal drops from starting row $a$ through starting row $b$.
If the next run starts at $z$, then

$$
u(b-a)\le 8(z-b).
$$

Indeed $F_h(a)-F_h(b)\le2$ and $aF_h(a)\ge bF_h(b)$, giving
$F_h(b)(b-a)\le2b$. Across the gap, $F_h(b)-F_h(z)\ge u-2$
while the [slope estimate](analytic/ReversalSlope.lean) gives
$b(F_h(b)-F_h(z))\le2F_h(b)(z-b)$. Together they give the displayed
inequality. For the last run we have $u(b-a)\le8b$.

The gaps between runs are disjoint. Their lengths pay for the spans
of all the runs, leaving one extra start per run. Above $m/u$ every
drop is at most $hu^2+1$. For $1\le h\le u$ the condition $u^5\le m$
absorbs the extra starts. [Packing the runs](analytic/ReversalPack.lean)
gives at most $18m/(uh)$ starts with this return distance.

Summing in $h$ costs a harmonic sum. Rows through $m/u$ cost at most
$m/u$, and starts with no return within $u$ positions cost at most
$2m/u$. This proves the count. For $u<4$ the trivial count $m$
already suffices.

### Combine all the widths

Let $U=2QR$, the largest width we need. For a cutoff $n$ write

$$
A_x(n)=\sum_{j=1}^{n}|J(\lfloor N/j\rfloor+x)\,\Delta E_j|.
$$

The magnitude of a row error through $m$ is at most $1+\log m$.
Each width therefore costs at most $B/u$ where
$B=21m(1+\log U)(1+\log m)$. Let
$H(k)=\sum_{i=1}^k |a_i|/i$ for the removal coefficients $a_i$.
The [combined estimate](analytic/ReversalMass.lean) is

$$
A_x(m)\le (12H(K)H(R)+2)B.
$$

To keep the signs while proving this absolute bound, multiply each
row by the sign that makes its total contribution nonnegative.
The same bound $B/u$ holds at each width. The two endpoints of
each adjacent band can then cancel before estimating the sum.
The [two clipped intervals](analytic/ShiftWidth.lean) give the factor
$12H(K)$, the second removal sum gives $H(R)$ and the two endpoints
of the relocated interval add at most $2B$.

Since $U\le2K^3$, eventually $U^5\le m$. With
$H(k)\le3(1+\log k)^2$, the estimate is
$O(m(1+\log m)(1+\log K)^5)$. The [scale calculation](analytic/ReversalScale.lean)
absorbs these logarithms to obtain $A_x(m)\sqrt K\le C S$ for one
constant $C$ independent of $x$.

## Beyond the square root

For $m<j\le\lfloor N/b\rfloor$ consecutive rows can share a quotient.
If $2u\le b\le m$, the [wide-band count](analytic/ReversalWide.lean)
bounds hits in that range by $4\lfloor N/b\rfloor/u$.
For each matching quotient $t$, use the $u$ bands ending at $t$.
These blocks are disjoint. The continuous widths $N/(t(t+1))$
decrease and are at least one for $t<m$, so we can pay for $u$
copies of the final band's integer width using at most twice the
continuous width of its block. Summing the continuous widths
telescopes.

Together the two estimates give the [window theorem](analytic/ReversalWindow.lean).
For any integer $2U\le b\le m$, write $n=\lfloor N/b\rfloor$ and
let $P_b(x)$ be the part of the final unit step on rows $j>n$.
It is the following signed sum over original quotient bands.

$$
P_b(x)=\sum_{t=Qe}^{b-1} J(t+x)
\left[E(\lfloor N/t\rfloor)-E(\lfloor N/(t+1)\rfloor)\right].
$$

For some absolute constant $C$ and all sufficiently large $m$, put
$\delta_b=C(m/b)S/\sqrt K$. Then, uniformly in the offset,

$$
A_x(n)\le\delta_b,\qquad
\left|D(x)-\sum_{s=1}^x P_b(s)\right|\le x\delta_b.
$$

For a positive first reversal we additionally have

$$
\left|\ |D(x)|-\big(|T(0)|+|P_b(x)|-|T(x-1)|\big)\ \right|
\le\delta_b.
$$

The last inequality has no factor $x$. It estimates the excess in
the final step. The starting magnitude is still present.

For instance, choose $b=\lceil m/K^{1/4}\rceil$. Then the discarded
prefix extends to about $mK^{1/4}$ rows. Its cost on the last step
is $O(S/K^{1/4})$ for **every** reversal time. For the whole change
we get the same saving multiplied by $x$. At $b=m$ the error for
the whole change is at most $CxS/\sqrt K$, which fits the target
whenever $x=O(\sqrt K)$.

## What remains open?

The earlier [guaranteed reversal distance](MIX.md#two-kinds-of-cancellation)
is $QR(2QR+1)$, which can grow on the order of $K^6$. Neither of
the two small observed reversal times supplies a general waiting
time bound. The final-step estimate controls the error in measuring
the overshoot, while an estimate for $T(0)$ itself is still needed.

A concrete next test is to group the remaining bands by doubling
the quotient $t$ and bound their **signed** contributions to the
change. In the scans, consecutive ranges often have similar absolute
costs but quite different signed totals. A proof needs a uniform
estimate and a way to sum the ranges without losing the target scale.
Even that would address just the first group of the [unpaired
bound](COMBINED.md). The Riemann hypothesis remains open here.

## Reproduce

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp reversal_scan.cpp -o /tmp/reversal-scan
/tmp/reversal-scan > /tmp/reversal.csv
python3 reversal_checks.py /tmp/reversal.csv
python3 reversal_figure.py
~~~

The [scanner](reversal_scan.cpp) sieves whole strips before taking
absolute values, extending the sieve when a strip crosses a block
edge. It computes jumps from the depth coefficients and uses the
[shared integer log enclosures](mix_log.hpp). The [checker](reversal_checks.py)
validates the counts and widths, checks the first range from the
individual parity patterns and compares the sums with the earlier
[direct translated readings](mix-examples.csv).

The [CSV](reversal-examples.csv) stores costs in billionths, rounded
outwards. Bin $-1$ gives totals. Bin $-2$ selects $y\ge m+x$, exactly
the rows $j\le m$ for the **final step**. For the full strip at $x>1$
that cutoff can miss earlier crossings from rows at or just below $m$. The other bins
partition the boundaries into doubling ranges. Use <code>--write</code>
on the checker to refresh the table. The [Lean audit](analytic/README.md)
uses no data from the scans.
