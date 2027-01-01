# How far can we get without pairing?

At $m=920$, one group overshoots its proposed allowance by 43.5%.
We can now cover **all three complete groups at that height** with a
single theorem. It uses the fact that, when the starting band doubles,
one interval of rows ends exactly where the next begins.

The theorem works at every height and charges each stretch separately.
It handles the final groups. **Bounding the remaining groups is open.**
The new bound allows a constant larger than one.

![The final groups are covered. Two groups remain at 9,497 and five at 131,072.](figures/combined-cut.svg)

## The question

The [stretch study](STRETCHES.md) asks whether a single constant $C$
works at every integer $m\ge2$ in

$$
T(m) \le C m (\log m)^2.
$$

Here $T$ is the sum of costs over complete groups of bands at height
$m^2$. Put $L=1+\lfloor\log m\rfloor$ and $K=5L-1$. Logs are natural
unless marked otherwise. Group starts are $Q=15L,30L,60L,\ldots$
with $2Q\le m$. A band $q$ contains all integer rows $j$ with
$\lfloor m^2/j\rfloor=q$. The group contains bands $Q$ through $2Q-1$.

* **Early**, $Q^2<Km$. Take the absolute value of the weighted sum
  of prime log errors over the group.
* **Late**, $Q^2\ge Km$. Compare [neighbouring prime log densities](NEIGHBOURS.md).
  Break at each sign change or zero of the cumulative weight. Add the
  absolute values of the signed subtotals on all the stretches.

Both rules allow cancellation inside a subtotal. Neither requires
cancellation between subtotals. A uniform bound on $T$ would imply
the Riemann hypothesis (RH).

## The part we can bound

Let $a_r$ be the [removal coefficients](INTERVAL-OVERLAP.md) of the
overlap construction and let $W=\sum_{r=1}^K |a_r|$. Keep the group at $Q$
in $T_{\rm keep}$ precisely when $QK^2<mW$. All other complete groups
form the tail. This test is independent of the prime sums.

[Lean proves](analytic/CombinedTail.lean) the unconditional estimate

$$
\boxed{0\le T(m)-T_{\rm keep}(m)\le 15 m K^2.}
$$

Since $K\le15\log m$ for $m\ge2$, the cost of the omitted groups
is at most $3375 m(\log m)^2$. This constant is deliberately loose.
The result concerns the order of growth.

The [two reductions in Lean](analytic/CombinedCore.lean) have different conclusions.

* Bounding $T_{\rm keep}(m)$ by a constant times $m(\log m)^2$
  is **equivalent to the full unpaired bound**. One direction drops
  nonnegative costs. The other adds the tail estimate.
* Keep the signs of the early sums and of all the stretch subtotals
  in those same groups. Bounding the absolute value of this **signed**
  total on the same scale is **equivalent to RH**. The signed sum
  changes by at most the cost we removed.

We have no converse from RH to the unpaired bound.

## Why the tail fits

### 1. Measure the weights more closely

The [coefficient identity](analytic/CombinedWeight.lean) gives

$$
a_n=\mu(n)+
\begin{cases}
2a_{n/2} & 2\mid n,\\
0 & 2\nmid n.
\end{cases}
$$

Indeed the alternating sign at a positive integer is one minus twice
the indicator that it is even. In the defining divisor sum for the
removal coefficients, move this factor of two to the coefficients.
The resulting divisor sum is one at $n=1$ and zero otherwise.
Möbius inversion identifies the new coefficients with $\mu$.

Writing $W(k)=\sum_{r\le k}|a_r|$ and using $|\mu|\le1$ gives

$$
W(k)\le k+2W(\lfloor k/2\rfloor)
      \le k(1+\lfloor\log_2 k\rfloor)\quad(k\ge1).
$$

The earlier bound $K^2$ alone would put the guaranteed cutoff at
$Q=m$, beyond every complete group. The new bound guarantees that
all retained starts satisfy

$$
Q < \frac{m(1+\lfloor\log_2 K\rfloor)}{K}.
$$

Using the exact $W$ can do better. At $K=59$, the three numbers are
$K^2=3{,}481$, $K(1+\lfloor\log_2 K\rfloor)=354$ and $W=97$.

### 2. Charge each group to its own rows

Put $x_Q=\lfloor m^2/Q\rfloor$. The group covers exactly the rows
in $(x_{2Q},x_Q]$. Write $\theta(x)=\sum_{p\le x}\log p$, summing
over primes. The overlap mask has size at most three. Thus each
band weight $w_q$ and its row-weighted average $\bar w$ have size
at most $3W$.

The [group estimates](analytic/CombinedGroup.lean) now follow.

* For an early group the triangle inequality gives
  $3W(\theta(x_Q)-\theta(x_{2Q})+x_Q-x_{2Q})$ as an upper bound.
* In a late group choose reference density zero in the
  [stretch inequality](analytic/StretchBound.lean). Each band then
  contributes at most $|w_q-\bar w|$ times the sum of its prime
  logarithms. The entire group costs at most
  $6W(\theta(x_Q)-\theta(x_{2Q}))$, regardless of the stretch count.

In particular, both are bounded by $6W(U_Q-U_{2Q})$, with
$U_Q=\theta(x_Q)+x_Q$.

### 3. Cancel the shared endpoints

If the first omitted start is $A$, the upper bounds
[telescope](analytic/CombinedSplit.lean) to at most $6W U_A$.
There is no rounding loss between groups. Each integer endpoint
is shared exactly. The elementary Chebyshev estimate
$\theta(x)\le x\log4\le 3x/2$ gives

$$
6W U_A\le 15W x_A \le 15 W m^2/A \le 15 m K^2,
$$

where the last step is precisely $AK^2\ge mW$. If no group is
omitted the left side of the tail bound is zero.

## Why the same argument cannot cover everything

Can we charge each individual row its absolute error and extend the
estimate back to the first band? **No, even for the actual primes.**

Take $m=2^{22}=4{,}194{,}304$. Then $L=16$ and the first band
$q=240$ has weight $-8$ and contains 304,152,595 rows. At any integer
$j\ge8$ the increment of $\theta$ is either zero or at least two.
Subtracting one gives an error of magnitude at least one on every row.
Charging this one band row by row therefore costs at least
$2{,}433{,}220{,}760$, more than $2m(\log m)^2$. This example uses
integer endpoints and a lower bound, without scanning the primes to
that height.

The [general obstruction](analytic/CombinedBarrier.lean) is stronger.
For **every** $C\ge0$ and **every** minimum height, there is a larger
or equal $m$ whose first group is complete, early and retained, with

$$
\sum_{x_{q+1}< j\le x_q}
  |w_q(\theta(j)-\theta(j-1)-1)| > C m(\log m)^2,
\qquad q=15L .
$$

* [At the first band](analytic/CombinedFirst.lean), the only surviving
  denominator in the weight formula is $5L=K+1$. Its weight is
  $a_{5L}$. At $L=2^{t+1}$ the doubling identity gives $a_{5L}=-2^t$.
* [The band length](analytic/CombinedRows.lean) is at least
  $m^2/(4q^2)$ when $2q\le m$. Even using just $|w_q|\ge1$, the
  proposed row cost is then at least $m^2/(900L^2)$.
* [Such levels occur](analytic/CombinedLevel.lean) with $m$ exceeding
  any fixed multiple of $L^4$. One can take
  $m=\lfloor e^{L-1}\rfloor+1$ for sufficiently large powers of two $L$.
  Since $\log m<L$, these heights give the claimed failures.

The original definition of $T$ keeps the rows of the first group
signed until they have been added. The obstruction explains why the
order of summation matters. It provides no counterexample to the
unpaired bound.

## How much remains in the finite scan?

The [replay](combined_checks.py) uses both scans through $m=131{,}072$.
It verifies that the tail includes **527,619 of 1,008,821 groups**
and **33,907,734 of 34,351,238 late stretches**. These are counts of
objects in a finite range. They do not measure the percentage of the
error or predict a limiting fraction.

| Range of $m$ | Early groups kept | Late groups kept | Peak of $T_{\rm keep}/(m\log^2m)$ | At $m$ |
|---|---:|---:|---:|---:|
| 2 to 65,536 | 191,339 | 0 | [0.161410178, 0.161410344] | 9,497 |
| 65,537 to 131,072 | 262,144 | 27,719 | [0.101969228, 0.101970171] | 99,509 |

The first retained late group occurs at $m=103{,}354$. Its start
$Q=2{,}880$ first satisfies $2{,}880\cdot59^2<97m$ there. In this
range every retained late group has that same start and 16 stretches.

At the peak $m=9{,}497$, only two early groups remain. The groups
starting at 150 and 300 contribute about $-58{,}340$ and $+70{,}244$.
The unpaired problem charges both in full. A proof relying on their
opposite signs would address the signed test instead.

**Next question.** Can we control the early groups by summing prime
errors across whole bands before applying any triangle inequality?
The first group is a concrete place to test this. Bounding it alone
would leave the other retained groups to handle.

## Reproduce

Build the two scanners and run both through 131,072 as in the
[stretch instructions](STRETCHES.md#reproduce-and-verify). With the
same raw files, run

~~~sh
python3 combined_checks.py /tmp/neighbours.csv /tmp/stretches.csv
python3 combined_figure.py
~~~

The checker reconstructs the weights in two ways, tests every group
estimate with integer enclosures, and matches the previous full
maxima. The [table](combined-scan.csv) uses billionths for ratios.
The columns labelled core and tail record independent maxima,
which may occur at different heights. Blank peak indices indicate
an identically zero component. Add the flag <code>--write</code> to
regenerate the table. [Audit the Lean proofs](analytic/README.md)
separately. The finite scan is not a premise of any theorem.
