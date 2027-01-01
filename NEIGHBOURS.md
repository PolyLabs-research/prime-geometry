# Where do neighbouring bands cancel?

At the square $16{,}384^2$, the first two groups of bands contribute
about $+45{,}857$ and $-43{,}434$. Together they leave roughly
$+2{,}423$. Could every large contribution be offset by the next one?

**The signs need not alternate.** At $360^2$ the first two groups
contribute about $+103$ and $+203$. In a scan through $65{,}536^2$,
167,231 adjacent pairs of complete groups had the same sign.

We found a different way to use the geometry **inside** a group.
Past an explicit cutoff, we can discard the group's average density
and use only differences between neighbouring prime log densities.
[Lean verifies](analytic/NeighbourBlocks.lean) that the total cost fits
the required error allowance, even if every discarded term has the
same sign.

![Opposite signs occur in 60.1% of early pairs and 52.1% of late pairs.](figures/neighbour-signs.svg)

The [local target](analytic/NeighbourTarget.lean) is to bound each
remaining reading by $C m\log m$ at all square heights $m^2$,
with one constant for all groups and heights. That would imply the
Riemann hypothesis (RH). All **445,620 complete groups** in the scan
satisfy the inequality with $C=1$. The general bound is open.

## What is a band?

At height $N=m^2$, place each integer row $j$ in the band numbered
$q=\lfloor N/j\rfloor$. Its rows are exactly

$$
  N/(q+1)<j\le N/q.
$$

Write $\ell_q$ for their count and $p_q$ for the sum of the natural
logarithms of the primes among them. Their **prime log density** is
$\rho_q=p_q/\ell_q$. For $1\le q<m$, [each band has at least one
row](analytic/NeighbourDensity.lean). The signed error of the band
is $p_q-\ell_q$.

The [overlap theorem](INTERVAL-OVERLAP.md) assigns each band a known
weight $w_q=H_K(q)$, with

$$
  L=1+\lfloor\log m\rfloor,\qquad K=5L-1.
$$

It gives the [exact band sum](analytic/NeighbourBands.lean)
$S(m)=\sum_{15L\le q<m} w_q(p_q-\ell_q)$. A bound
$|S(m)|=O(m\log^2m)$ is equivalent to RH.

Group the bands by doubling the starting quotient. Starting at
$Q=15L$, take $Q\le q<2Q$ and double $Q$ each time. A group is
complete if $2Q\le m$. For a complete group, put

$$
B_Q=\sum_{q=Q}^{2Q-1} w_q(p_q-\ell_q),\qquad
D_Q=\sum_{q=Q}^{2Q-1} w_q\ell_q.
$$

The sign comparisons in the diagram use $B_Q$ throughout.
Among [380,263 adjacent pairs](neighbour-signs.csv) of complete
groups, 213,032 had opposite signs. Each pair is counted once, so
a group can occur in two pairs. These are descriptive counts. They
give no independence assumption or lower bound on the size of cancellation.

## Remove the group average

Because bands have different sizes, take averages **over rows**.
In a complete group let

$$
\bar w=\frac{D_Q}{\sum_q\ell_q},\qquad
\bar\rho=\frac{\sum_q p_q}{\sum_q\ell_q},\qquad
P_q=\sum_{t=Q}^q(w_t-\bar w)\ell_t.
$$

The last prefix $P_{2Q-1}$ is exactly zero. Thus summation by parts
gives the [identity in Lean](analytic/NeighbourAverage.lean)

$$
\boxed{B_Q=J_Q+(\bar\rho-1)D_Q,\qquad
J_Q=\sum_{q=Q}^{2Q-2} P_q(\rho_q-\rho_{q+1}).}
$$

No difference crosses a group boundary. Adding the same constant to
every density in the group leaves $J_Q$ unchanged. This separates
variation from one band to the next from a single average error.

## Which averages can we afford to drop?

Use the reading

$$
R_Q=\begin{cases}
B_Q & Q^2<Km\quad\text{(early)},\\
J_Q & Q^2\ge Km\quad\text{(late)}.
\end{cases}
$$

The cutoff is sufficient. We have no claim of optimality.
The following bounds explain why it works.

1. **A sharp cancellation bound for the basic weights.**
   The period-120 sequence $c$ from the [overlap note](INTERVAL-OVERLAP.md)
   has prefix sums ranging from $-6$ to $5$. Repeating every weight
   $r$ times stretches these bounds to $-6r$ and $5r$. Hence every
   consecutive sum has absolute value at most $11r$, attained from
   $60r$ through $64r-1$. With the removal coefficients $a_r$,
   [Lean obtains](analytic/NeighbourMask.lean)
   $\left|\sum_{u\le q<v} w_q\right|\le 11\sum_{r\le K}r|a_r|\le11K^3$.
   This bound is independent of the number of bands.

2. **Unequal lengths.**
   The real lengths $N/q-N/(q+1)$ decrease.
   [Abel summation](analytic/NeighbourAbel.lean) bounds their weighted
   sum by the discrepancy times the first length. Replacing both
   endpoints by floors changes each length by at most one. With
   $|w_q|\le3K^2$, the [signed integer lengths](analytic/NeighbourDrift.lean)
   satisfy

$$
   |D_Q|\le 11K^3 m^2/Q^2+3K^2 Q.
$$

3. **A geometric series.** The elementary Chebyshev bound
   $\theta(x)\le x\log4$ gives $|\bar\rho-1|\le3$, since a complete
   group contains at least half the rows through its upper endpoint.
   For the first late group $K^3 m^2/Q^2\le K^2m$. This term quarters
   at each doubling. The sum of complete group starts is at most $m$.
   Therefore [all discarded averages together](analytic/NeighbourBlocks.lean)
   satisfy

$$
   \sum_{Q\ \mathrm{late}}|B_Q-J_Q|
   \le (33\cdot 4/3+9)K^2m=53K^2m.
$$

An incomplete last group touches only rows through $2m$ and costs at
most $18K^2m$. With $T(m)=\sum_{Q\ \mathrm{complete}}R_Q$, we obtain
[the following two statements](analytic/NeighbourCriterion.lean).

* **Unconditional recovery.** $|S(m)-T(m)|\le71K^2m$.
* **Equivalent to RH.** $|T(m)|=O(m\log^2m)$.

Here $K=O(\log m)$. There are at most $2\log m$ complete groups.
Consequently [a sufficient local estimate](analytic/NeighbourLocal.lean)
is $|R_Q|\le C m\log m$ at each visited group. This last condition
could be stronger than RH. Only the signed total has been proved equivalent.

## How large is a single reading?

We scanned every integer $2\le m\le65{,}536$. There are 511,072
nonempty groups including incomplete last groups. The
[peak table](neighbour-peaks.csv) records maxima of
$|R_Q|/(m\log m)$ over complete groups, by level and by reading.

| Reading | Groups | Peak at $m$ | $Q$ | Enclosure for peak |
|---|---:|---:|---:|---:|
| Early $B_Q$ | 221,496 | 13,479 | 300 | [0.927978305, 0.927979309] |
| Late $J_Q$ | 224,124 | 602 | 210 | [0.930883525, 0.930883681] |

At $m=602$ the group runs from $q=210$ through $419$ and contains
863 rows. Its signed total $B_Q$ is about 3,597.71. The density
correction accounts for about 11.06, leaving $J_Q$ near 3,586.65.
The 209 individual differences after weighting have absolute values
adding to about 1,168,226.

![At m = 602, positive and negative contributions leave about 3,587 from an absolute total near 1.17 million.](figures/neighbour-peak.svg)

### What is cancelling inside this group?

The centred prefix $P_q$ changes sign just once before ending at zero.
Here are [direct numerical sums](neighbour_figure.py) of the terms
$P_q(\rho_q-\rho_{q+1})$, grouped by the sign of $P_q$.

| Left quotient of each comparison | Sign of $P_q$ | Signed subtotal |
|---|---|---:|
| 210 through 308 | Positive | +2,788.73 |
| 309 through 418 | Negative | +797.92 |

Both subtotals are positive. The cancellation occurs **within** each
stretch. At $m=16{,}384$ and $Q=1{,}200$ there are eight stretches.
The sum of the absolute values of their subtotals is about 28,295,
compared with 46.7 million for individual terms. The signed total
is about $-8{,}382$.

Does the sum of the absolute values of these subtotals stay within
$O(m\log m)$ uniformly in the late groups? The [follow-up study](STRETCHES.md)
finds 12 failures for the specific constant one. Pairing consecutive
stretches before taking absolute values removes all 12 in the scan.
Both uniform estimates are open. The early groups still require a
separate estimate.

## Reproduce the scan

Use Python 3.10 or later and GCC with 128-bit integer support.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv neighbour_scan.cpp -o /tmp/neighbour-scan
/tmp/neighbour-scan > /tmp/neighbour.csv
python3 neighbour_checks.py /tmp/neighbour.csv
python3 neighbour_figure.py
~~~

The [scanner](neighbour_scan.cpp) uses the [integer logarithm bounds](scan_prefix.hpp)
from the [earlier scan](DYADIC-MOMENTS.md#reproduce-the-results).
It computes the weights by two formulas and encloses each signed
sum in billionths. For a late group, the [checker](neighbour_checks.py)
subtracts the average correction with integer interval arithmetic before
normalising. It verifies the entire sequence of group boundaries and
separates each maximum from the next largest upper bound.

Two signed intervals straddled zero at the initial precision. Repeating
the logarithm calculation with 18 terms and a scale of $10^{15}$ gives
a positive sign at $(m,Q)=(34{,}448,165)$ and a negative sign at
$(62{,}933,720)$. All adjacent-pair signs were resolved. The checker
also compares 2,647 groups with direct floating-point sums, including
the neighbouring-density formula, as a separate sanity check.

The [example rows](neighbour-examples.csv) use billionths except for
the indices and exact signed integer length. Run the checker with
the additional flag `--write` to regenerate the three compact CSV files.
[Build and audit the Lean results](analytic/README.md) separately.
The formal proofs do not depend on the scan.
