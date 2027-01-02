# Where do the larger rows cancel?

Slide the weights along the quotient axis until the signed prime error
first crosses zero. [The earlier estimate](REVERSAL.md) controls one
step on the rows through $m$ at height $m^2$. **What stops the much
larger rows from piling up in the same direction?**

We can now remove two sources of cost. At each width, consecutive hits
carry opposite signs. Pair them from the wide end of the quotient bands
and the only possible leftover is at the narrow end. Also, full periods
of shifts cancel exactly. Even if the first reversal takes a long time,
[Lean proves](analytic/UpperSaving.lean) that the total contribution of
the leftovers is negligible on the scale $S=m(\log m)^2$.

The complete pairs are the hard part. In our two examples, keeping their
signs across several quotient ranges makes a substantial difference.

![Pairing from the left leaves a single narrow band. Keeping pairs signed across all ranges at each width brings both final-step costs below 8% of the target.](figures/upper-pairs.svg)

## Where to take absolute values

For a prime row $j$ the error is $\log j-1$. For every other row it is
$-1$. First add the errors of all rows with the same quotient
$t=\lfloor m^2/j\rfloor$. This gives the **band error** $z_t$.
A weight of width $u$ jumps at multiples of $u$. In a step ending at
offset $x$, a **hit** is a quotient for which $u$ divides $t+x$.
A width can appear many times in the weights. Add its coefficients
first and call their sum $\kappa_u$.

The figure uses a small example with $12\le t<26$, $u=3$ and $x=2$.
The five hits contribute

$$
(z_{13}-z_{16})+(z_{19}-z_{22})+z_{25}
$$

before multiplying by the width coefficient. Adding the magnitudes of
the pairs loses any cancellation between the first two parentheses.

The table uses the **last unit step** at the [first reversal](MIX.md).
It counts only rows above $m$. Each percentage uses $S$ as its denominator.
The signed values keep their direction.

| Final step | $m=69{,}694{,}507$ | $m=87{,}931{,}248$ |
|---|---:|---:|
| Offset $x$ | 3 | 1 |
| Distinct widths with nonzero coefficient | 16,895 | 19,140 |
| Complete pairs | 39,050,668 | 49,977,908 |
| Unmatched hits | 8,527 | 9,568 |
| Sum of magnitudes of all hits | 112.438% | 113.292% |
| One magnitude per complete pair | 75.307% | 75.626% |
| One per width and doubling range | 18.043% | 16.737% |
| One per width across all ranges | **7.945%** | **7.053%** |
| Sum of magnitudes of unmatched hits | 0.00464% | 0.00219% |
| Signed total including unmatched hits | +0.63889% | −0.64505% |

For the doubling test we assign a pair to the range
$2^i Qe\le t<2^{i+1}Qe$ containing its **first** quotient. We keep
all the signs inside each group. The pair, range and width costs
exclude unmatched hits. [All four measured steps](upper-examples.csv)
show a further reduction when the ranges are added at a fixed width.

There is a useful benchmark. Adding all widths at each **band** before
taking magnitudes gave 13.164% and 13.295% in the [previous study](REVERSAL.md).
In both scans, splitting by width and then by range costs more than that.
Combining the ranges at each width, even after paying for the leftovers,
costs less. The signed total is the same in both orders.

## Why the unpaired hit is cheap

Use the [relocated group's parameters and weights](MIX.md#one-coefficient-for-each-row).
Write $N=m^2$, $L=1+\lfloor\log m\rfloor$, $K=5L-1$, $Q=15L$,
$R=\lfloor\min(K^3,\lfloor\sqrt{Km}\rfloor)/Q\rfloor$ and $U=2QR$.
Let $d<e$ be the first two surviving indices above $R$. Put $A=Qe$.
Assume $1\le d<e\le 2R$ and $2U\le m$. These conditions hold in both
scans and eventually in the proof.

The larger rows $m<j\le\lfloor N/A\rfloor$ correspond exactly to
$A\le t<m$. With $E(n)=\theta(n)-n$ their errors sum to

$$
z_t=E(\lfloor N/t\rfloor)-E(\lfloor N/(t+1)\rfloor).
$$

Let $s_u(v)$ be zero off the multiples of $u$, and $(-1)^{v/u-1}$
at positive multiples. The [width expansion](analytic/UpperForm.lean)
of one larger-row jump is $J_>(x)=\sum_{u=1}^U \kappa_u F_u(x)$ with

$$
F_u(x)=\sum_{t=A}^{m-1}s_u(t+x)z_t.
$$

Divide the quotients into blocks of length $u$ starting at $A$. The
first hit in a complete block has a partner exactly $u$ places later
if the next block reaches that far. Starting with block zero, pair each
even block with the following odd block. The [pairing identity](analytic/UpperPairs.lean)
is $F_u(x)=p_u(x)+E_u(x)$, where

$$
p_u(x)=\sum_{\substack{A\le t,\ t+u<m\\
                    \lfloor(t-A)/u\rfloor\ \mathrm{even}}}
        s_u(t+x)\,(z_t-z_{t+u}).
$$

The leftover $E_u(x)$ can have at most one hit,
since $m-u\le t<m$. This forces $t\ge m/2$, so the band contains at
most five rows. Each costs at most $1+\log(m^2)$. Consequently
[the edge estimate](analytic/UpperEdge.lean) gives
$|E_u(x)|\le C_m=5(1+\log(m^2))$.

## A long wait reduces to part of a single period

A shift by $u$ reverses every sign at that width. In particular,
$F_u(y+u)=-F_u(y)$, even when the last block is incomplete. For
$r_u=x\bmod 2u$ put

$$
I_u(x)=(\max(0,r_u-u),\min(r_u,u)]\cap\mathbb Z.
$$

[Lean checks](analytic/UpperFold.lean) that

$$
\sum_{y=1}^{x}F_u(y)=\sum_{y\in I_u(x)}F_u(y).
$$

For example, with $u=3$ and $x=10$, the first six steps cancel.
Of the four remaining steps, the fourth cancels the first. We keep
just offsets 2 and 3. In general at most $\min(x,u)$ terms survive.

Let $D_>(x)=\sum_{y=1}^x J_>(y)$. Write $J_p(x)$ and $D_p(x)$ for
the corresponding sums using only the complete pairs, with each run
reduced to $I_u(x)$. The [endpoint estimate](analytic/ReversalMass.lean)
uses

$$
H=12 H_K H_R +2,\qquad H_n=\sum_{i=1}^n |a_i|/i,
$$

where $a_i$ are the removal coefficients. If the error at every width
$Q\le u\le U$ is at most $B/u$, the combined error is at most $HB$.
Applying this with $B=U C_m$ and $B=U^2 C_m$ gives
[the two finite bounds](analytic/UpperControl.lean)

$$
|J_>(x)-J_p(x)|\le H U C_m,\qquad
|D_>(x)-D_p(x)|\le H U^2 C_m.
$$

Both estimates hold for **every offset**. Since $U^5\le m$ eventually,
[paired_upper_saving](analytic/UpperSaving.lean) bounds both errors by
$O(S/(U^3\sqrt K))$. The finite scans use the explicit $2U\le m$
condition, well before the fifth-power estimate applies.

Adding back the [smaller rows](REVERSAL.md) gives, for the full
translated reading $T$ and any positive $x$,

$$
\begin{aligned}
T(x)-T(x-1)&=J_p(x)+O(S/\sqrt K),\\
T(x)-T(0)&=D_p(x)+O((x+1)S/\sqrt K).
\end{aligned}
$$

[paired_reading_window](analytic/UpperSaving.lean) proves these two
statements with uniform constants. The factor $x$ still charges the
smaller rows over a long wait.

## How much do we lose by taking the worst interval?

One sufficient condition is to bound the span of the prefix sums of
$p_u(1),\ldots,p_u(u)$ at each width. The span is the difference
between the largest and smallest prefixes, including the empty prefix.
It equals

$$
M_u=\max_{0\le l\le h\le u}\left|\sum_{l<y\le h}p_u(y)\right|.
$$

[paired_span_bound](analytic/UpperSpan.lean) proves that $uM_u\le B$
for every $Q\le u\le U$ implies both $|J_p(x)|\le HB$ and
$|D_p(x)|\le HB$ for **every** positive $x$.

We measured every offset in the first half-period at five widths per
scan. We chose the smallest, middle and largest active widths, plus
$Qd$ and $Qe$. The [ten witnesses](upper-spans.csv) include the
following intervals at the largest widths.

| $m$ | Width $u$ | Interval $(l,h]$ | $uM_u/S$ | $H uM_u/S$ |
|---|---:|---:|---:|---:|
| 69,694,507 | 161,880 | (29,480, 62,020] | 2.877411 | 2,694.29 |
| 87,931,248 | 181,830 | (53,631, 161,511] | 2.827592 | 2,684.69 |

Even these single widths force the bound $HB$ above **2,600 times
the target** in both examples. The actual error can be much smaller. An arbitrary interval
can have two interior endpoints. A folded run always touches one end of the half-period. Moreover the same $x$ sets the interval for every
width. Taking the worst interval independently loses both restrictions.
Two finite examples cannot rule out an asymptotic estimate.

## Keep the same shift at every width

An alternative uses the actual coefficients after merging equal widths.
[paired_common_offset](analytic/UpperWeights.lean) proves

$$
\boxed{
|D_>(x)|\le
\sum_{u=1}^U |\kappa_u|
\left(\left|\sum_{y\in I_u(x)} p_u(y)\right|
      + \min(x,u) C_m\right).
}
$$

This bound asks only for the interval selected by $x$ at each width.
It leaves every pair signed until the width total is formed. In the
examples $x$ is smaller than every active width, so the offset set
is simply $1,\ldots,x$. We evaluated that formula at the first
reversal of the **full** reading.

| Entire change on rows above $m$, divided by $S$ | Shift 3, first scan | Shift 1, second scan |
|---|---:|---:|
| Paired part with one magnitude per width | 12.040405% | 7.053043% |
| Bound including the theoretical edge allowance | **13.475297%** | **7.451518%** |
| Measured sum of absolute edge contributions | 0.008131% | 0.002190% |
| Actual signed change, including edges | +0.669429% | −0.645051% |

The theoretical allowance charges five rows with maximal error to
every possible leftover. The measured edge cost adds the absolute
values of the actual unmatched hits over all steps. The first scan
has three steps, so its last-step and whole-change figures differ.

**The next study** [compares the widths](COMMON.md) at 8,192 offsets
and gives a direct half-period identity. The original target here
is a uniform bound at the first reversal for
the weighted sum of paired magnitudes in the box. One way to test
it is to group widths by the length of the interval actually selected
by $x$ and track the corresponding coefficient mass. The results above
control the edge separately even at late reversals. The paired estimate,
the accumulated smaller rows for a long wait, and the remaining groups
in the [unpaired bound](COMBINED.md) are still open. These results
do not prove the Riemann hypothesis.

## Reproduce

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp upper_scan.cpp -o /tmp/upper-scan
/tmp/upper-scan > /tmp/upper.csv
python3 upper_checks.py /tmp/upper.csv
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp upper_span.cpp -o /tmp/upper-span
/tmp/upper-span > /tmp/upper-spans.csv
python3 upper_span_checks.py /tmp/upper-spans.csv
python3 upper_figure.py
~~~

The [step scanner](upper_scan.cpp) sieves rows in blocks ending on
band boundaries. It uses the [integer log enclosures](mix_log.hpp)
and rounds CSV endpoints outwards to billionths. The [step checker](upper_checks.py)
rebuilds coefficients by differencing weights, rechecks every edge
from the high end with a separate sieve and compares both signed sums
with the [earlier scan](reversal-examples.csv).

The [span scanner](upper_span.cpp) sends each eligible pair to its
unique offset $y=u-(t\bmod u)$ in the first half-period. It checks
that the enclosures separate both extreme prefixes from every other
prefix. The [span checker](upper_span_checks.py) uses rational bounds
for $\log m$ and exact harmonic factors to verify the scale ratios
and compute the bound at the common offset. The two scanners share
the band arithmetic. Run them separately with about 2 GB of free RAM.
The [Lean audit](analytic/README.md) uses no numerical input.
