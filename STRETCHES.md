# When should we take absolute values?

At $m=654$, two neighbouring stretches contribute approximately
$-2{,}429.41$ and $+2{,}380.87$. Counting their sizes separately costs
$4{,}810.28$, above the proposed allowance $m\log m\approx 4{,}240$.
Adding first costs just $48.55$. **Can we keep that cancellation
without having to use the signed sum of the entire group?**

![At m = 654 and 920 the separate costs exceed one. At 602 both stretches contribute with the same sign.](figures/stretch-pairs.svg)

We tested the rule of adding **two consecutive stretches at a time**.
We chose it after finding 12 failures for separate stretches through
$m=65{,}536$, then tested it unchanged on the next 65,536 integers.
[Lean proves](analytic/StretchCriterion.lean) that a uniform bound on the
resulting costs would imply the Riemann hypothesis (RH). The uniform
bound remains open.

## What is a stretch?

Start with the [neighbouring-band comparison](NEIGHBOURS.md). Put
$N=m^2$, $L=1+\lfloor\log m\rfloor$ and $K=5L-1$. The complete groups
start at $Q=15L\cdot2^i$ for $i\ge0$ with $2Q\le m$.
Each contains the bands $Q\le q<2Q$. Band $q$ contains the integer rows
$N/(q+1)<j\le N/q$. Write $\ell_q$ for their number, $p_q$ for the
sum of the natural logarithms of their primes, and $\rho_q=p_q/\ell_q$.

The [overlap weights](INTERVAL-OVERLAP.md) $w_q$ give the coefficients

$$
\bar w=\frac{\sum_q w_q\ell_q}{\sum_q\ell_q},\qquad
P_q=\sum_{t=Q}^q (w_t-\bar w)\ell_t,\qquad
J_Q=\sum_{q=Q}^{2Q-2} P_q(\rho_q-\rho_{q+1}).
$$

Here $P_{Q-1}=P_{2Q-1}=0$. A **stretch** is a maximal consecutive set
of comparisons where $P_q$ is strictly positive or strictly negative.
A zero ends a stretch and contributes nothing. The split is determined
before inspecting any prime sums. It uses the signs of the coefficients,
which need not agree with the signs of the contributions.

In order from left to right, let $X_i$ be the signed sum of the
comparisons on stretch $i$. Compare two ways of charging for a group.

$$
A_Q=\sum_i |X_i|,\qquad
F_Q=|X_1+X_2|+|X_3+X_4|+\cdots .
$$

An odd last stretch stands alone. A stretch with subtotal zero still
occupies its place in the pair. Gaps of zero coefficients occupy no
place. When there are two stretches $F_Q=|J_Q|$. With three or more,
$F_Q$ can be larger.

## What can the geometry guarantee?

[Lean proves](analytic/StretchBound.lean) the following bound for every
complete group and every real reference density $c$.

$$
\boxed{|J_Q|\le F_Q\le A_Q\le
  \sum_{q=Q}^{2Q-1}|w_q-\bar w|\,|p_q-c\ell_q|.}
$$

The first two inequalities hold for [any grouping](analytic/StretchPairs.lean)
of the same subtotals. The last has **no factor counting the stretches**.

1. [Choose one sign per stretch](analytic/StretchDual.lean) so that its
   subtotal becomes nonnegative. Multiplying each coefficient by its
   stretch sign gives a new sequence $U_q$. Its reading is exactly $A_Q$.
2. [Each step can only shrink](analytic/StretchAbel.lean). Within a
   stretch both endpoints get the same sign multiplier. Across a break
   the original absolute step already equals $|P_{q-1}|+|P_q|$, the
   largest possible step for these magnitudes.
3. Both endpoint coefficients vanish. Summation by parts writes the new
   reading as $\sum_q(U_q-U_{q-1})(\rho_q-c)$. Use the step bound and
   $P_q-P_{q-1}=(w_q-\bar w)\ell_q$.

**Where extra information is needed.** Set $c=1$ and allow artificial
densities. Choose density 2 where the prefix steps up or stays flat,
and 0 where it steps down. Each step then contributes its absolute
size after summation by parts. [Lean verifies](analytic/StretchSharp.lean)
that $|J_Q|$ and $A_Q$ both attain the upper bound for this choice, so
every intermediate grouping does too. A uniform fractional saving over
this last bound would need some restriction on the densities. This
example makes no assertion that primes realise the artificial values.

## Three sufficient estimates

For early groups ($Q^2<Km$), keep the original absolute reading
$|B_Q|=|\sum_q w_q(p_q-\ell_q)|$. For late groups use $F_Q$. Call the
result $C_Q(m)$. The previous [signed criterion](analytic/NeighbourCriterion.lean)
uses $B_Q$ and $J_Q$ before taking any absolute values. Its total is
bounded in absolute value by $\sum_Q C_Q(m)$.

[StretchCriterion.lean](analytic/StretchCriterion.lean) proves that
any of these estimates, with one constant $C\ge0$ for all $m\ge2$,
would imply RH.

| Scope | Sufficient estimate | Lean theorem |
|---|---|---|
| Per complete group | $C_Q(m)\le C m\log m$ | `RH_of_paired_stretches` |
| All complete groups at one height | $\sum_Q C_Q(m)\le C m\log^2m$ | `RH_of_totalPairedCost` |
| All complete groups, separate stretches | $\sum_Q C'_Q(m)\le C m\log^2m$ | `RH_of_totalSeparateCost` |

Here $C'_Q$ replaces $F_Q$ by $A_Q$ in the late groups. The first
estimate implies the second with a possible change of constant because
there are at most $2\log m$ complete groups. The third implies the
second with the same constant because $F_Q\le A_Q$. Both summed
estimates allow large individual groups. All three require control
of the early groups too. Only the earlier signed criterion has been
proved equivalent to RH.

## What happens in the scan?

There are **1,008,821 complete groups** through $m=131{,}072$. Of these,
483,640 are early. The 525,181 late groups contain 34,351,238 stretches.
All the ratios below use natural logarithms. Each entry is an interval
enclosing the maximum over the indicated range of integer $m$.

| Cost divided by its proposed allowance | $2$ to $65{,}536$ | $65{,}537$ to $131{,}072$ |
|---|---:|---:|
| Early absolute reading over $m\log m$ | [0.927978305, 0.927979309] | [0.578686552, 0.578691829] |
| Separate stretches $A_Q/(m\log m)$ | [1.435074255, 1.435074459] | [0.573541311, 0.573541744] |
| Paired stretches $F_Q/(m\log m)$ | [0.930883528, 0.930883678] | [0.565184381, 0.565184814] |
| Absolute late reading $\lvert J_Q\rvert/(m\log m)$ | [0.930883528, 0.930883678] | [0.302687854, 0.302688288] |
| Total, separate over $m\log^2m$ | [0.341067271, 0.341067334] | [0.246247650, 0.246248651] |
| Total, paired over $m\log^2m$ | [0.278756314, 0.278756372] | [0.202320811, 0.202321812] |

### Twelve failures of the constant one

The [twelve exceptions](stretch-exceptions.csv) to $A_Q\le m\log m$
all have $Q=210$. They occur at

$$
m=647,648,649,652,654,656,660,\quad918,919,920,921,922.
$$

In each case the prefix is positive on comparisons 210 through 308,
then negative from 309 through 418. The same split occurs in **673
of the 677** late groups starting at 210. The sign change alone
therefore explains very little. At $m=920$, the most expensive
separate reading, the subtotals are about $+5{,}289.57$ and
$-3{,}720.43$. Pairing cuts the ratio from 1.43507 to 0.24993.

In every late group in the second range there were at least three
stretches. The separate bound already held there. The second range
tests whether pairing is sufficient on new heights, but gives no
evidence that pairing is necessary there.

### How much can regrouping buy?

The [largest paired ratio](stretch-peaks.csv) occurs at $m=602$,
$Q=210$. This group has two stretches, so pairing gives exactly
$|J_Q|$. Any way of regrouping the subtotals within this group must
pay at least that amount. **Pairing attains the smallest possible
worst ratio over this finite sample** among such regroupings.
The rule need not minimise the cost of each group individually.

The result still has content beyond groups of two. At $m=914$,
$Q=420$, three subtotals are approximately $-4{,}023.24$,
$+1{,}729.68$ and $-191.00$. Pairing the first two lowers the ratio
from 0.95385 to 0.39871. Among groups with three or more stretches,
the largest paired ratio is about 0.80117, at $m=852$, $Q=420$.

### Which estimate should we try to prove?

The **total with separate stretches** is a particularly simple
target. Its largest ratio is about 0.34107 at $m=920$, precisely
where the local estimate fails most strongly. It needs neither
pairing nor a separate cap per group. The twelve local failures
do not contradict it, and they do not rule out a larger uniform
constant for the local test either.

![At m = 920 one group uses 143.5% of its allowance. All three groups use 34.1% of the summed allowance.](figures/stretch-total.svg)

At $m=920$ the early group costs about $1{,}778$. The two late
groups cost about $9{,}010$ and $3{,}825$. Even adding all three
costs without cancellation uses only $14{,}613$ of the $42{,}846$
available under the summed estimate with $C=1$.

A concrete next question is whether we can bound the combined
contribution of the late groups by using the actual prime log sums
on the disjoint row intervals they cover. The sharpness example
shows why keeping only the prefix geometry and nonnegativity can
lose all the cancellation. A separate estimate for the early groups
would still be needed. The scan gives no bound beyond its range.

The [follow-up](COMBINED.md) bounds the final groups unconditionally by
summing over those disjoint intervals. It also shows why taking absolute
values on individual rows cannot handle the first band.

## Reproduce and verify

From the repository root, use Python 3.10 or later and GCC with
128-bit integer support. Both scanners default to the original
range. Pass the larger limit explicitly to include the second range.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv neighbour_scan.cpp -o /tmp/neighbour-scan
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv stretch_scan.cpp -o /tmp/stretch-scan
/tmp/neighbour-scan 131072 > /tmp/neighbours.csv
/tmp/stretch-scan 131072 > /tmp/stretches.csv
python3 stretch_checks.py /tmp/neighbours.csv /tmp/stretches.csv
python3 stretch_figure.py
~~~

The [stretch scanner](stretch_scan.cpp) multiplies $P_q$ by the
integer group length before testing its sign. At a band shared by
two stretches it allocates the two endpoint terms separately,
rounding every division outwards. Inside a stretch it combines them
by summation by parts. Both scans use the same [weight checks](neighbour_common.hpp)
and [logarithm enclosures](scan_prefix.hpp). They evaluate $J_Q$
by different formulas.

The [checker](stretch_checks.py) visits every expected group, compares
the enclosures of the absolute signed reading from both formulas,
and checks that every maximum is separated from all competitors.
Direct floating-point sums for 1,115 late groups serve as an extra
check. These include $m=9{,}986$, $Q=4{,}800$, where $P_{6719}=0$
splits two positive stretches. The numerical decisions use integer
bounds, independently of those floating-point sums.

The [peak table](stretch-peaks.csv) records ratios in billionths.
The final column bounds every other entry in the same sample.
Totals count only heights with a nonzero cost. The [exception table](stretch-exceptions.csv)
uses billionths for both ratios and the unnormalised signed reading.
Add the flag `--write` to regenerate both files.
[Build and audit the Lean proofs](analytic/README.md) separately.
They do not use the scan.
