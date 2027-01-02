# Can the class totals stay bounded as the height grows?

One class can contain **just one width**. That happens in both
[earlier scans](COMMON.md), and Lean proves it happens at arbitrarily
large heights with a coefficient we can compute exactly. There is no
second width in that class to cancel the first.

We can remove one part of every width at a cost that becomes negligible
as the height grows. The remaining part of the isolated class measures
a single error in the sum of the logarithms of the primes. So any proof
of the proposed bound must control that error. We also have a sufficient
test using a finite list of errors at each height. **The uniform bound
remains open.**

![At both heights, width 131,072 is alone in class 17. Its endpoint and alternating terms almost cancel.](figures/class-endpoint.svg)

**Update.** The [nested interval argument](NEST-CONVERSE.md) now
isolates one nonzero width at every sufficiently large height.
Its reading can contain two errors. Lean proves that a uniform bound
on the proposed class cost would imply RH.

## What is being bounded?

At the square height $N=m^2$, group widths by the exponent of two
dividing them. Widths 4, 12 and 20 belong to the same class. Give
each width its signed change $H_u$ over one half-period at the
starting point. Add within each class, then take magnitudes. Our
question is whether the following ratio stays bounded by a constant
independent of $m$.

$$
\frac{C(H)}{S},\qquad
C(H)=\sum_k\left|\sum_{1\le u\le U,\ \nu_2(u)=k}H_u\right|,
\qquad S=m(\log m)^2.
$$

We use the [first surviving pair and merged weights](COMMON.md#the-reading-and-the-two-kinds-of-runs).
Write $L=1+\lfloor\log m\rfloor$, $K=5L-1$, $Q=15L$ and
$R=\lfloor\min(K^3,\sqrt{Km})/Q\rfloor$. Let $d<e$ be the first
two surviving indices after $R$. Set $A=Qe$, $U=2QR$ and
$V=\lfloor N/A\rfloor$. The bound $C(H)=O(S)$ would control the
[first shifted group](analytic/CommonCentre.lean). Other groups
remain in the [full problem](COMBINED.md).

## What disappears as the height grows?

Write $E(x)=\theta(x)-x$ at integer arguments, where $\theta$ sums
$\log p$ over primes $p\le x$. Its increment $\delta_j=E(j)-E(j-1)$
is $-1$ with an extra $\log j$ when $j$ is prime. For $n_u=\lfloor N/u\rfloor$
the [half-period formula](analytic/CommonRows.lean) is

$$
H_u=\kappa_u\sum_{j=1}^V(-1)^{\lfloor n_u/j\rfloor}\delta_j.
$$

The negative signs select the odd quotients. Extend that selection to
all $j\le n_u$ and give back the terms past $V$. The resulting
[exact split](analytic/ClassCut.lean) is

$$
\begin{aligned}
F(n)&=\sum_{1\le j\le n,\ \lfloor n/j\rfloor\ \mathrm{odd}}\delta_j,\\
B_u&=E(V)+2\sum_{V<j\le n_u,\ \lfloor n_u/j\rfloor\ \mathrm{odd}}\delta_j,\\
H_u&=\kappa_u\big(B_u-2F(n_u)\big).
\end{aligned}
$$

For $u\ge A$ the extra sum is empty, so $B_u=E(V)$. In the next
range $u\le A\le 2u$ it gives $B_u=2E(n_u)-E(V)$.

The [complete alternating estimate](analytic/ShiftAlt.lean) gives
$|F(n)|\le c\sqrt n$. Choose a sign at each width to turn its weighted
contribution positive in the [boundary estimate](analytic/ClassMass.lean).
Since $u\le U$, $\sqrt{n_u}\le m\sqrt U/u$. Consequently

$$
2\sum_{u=1}^U |\kappa_u F(n_u)|
\le 1948 c\, m\sqrt U\,(1+\log K)^4=o(S).
$$

Here $U\le 2K^3$ and $K=O(\log m)$. Lean proves the
[vanishing ratio](analytic/ClassScale.lean) for any admissible pair.
Write $Y_u=\kappa_u B_u$. Changing the terms inside a grouped cost
changes the cost by at most the sum of the absolute changes. We get

$$
|C(H)-C(Y)|=o(S),\qquad
\boxed{C(H)=O(S)\quad\Longleftrightarrow\quad C(Y)=O(S)}.
$$

The [equivalence](analytic/ClassBound.lean) is unconditional. Each
side still asks for a bound at the original starting point.

## A necessary test from one width

If $u=2^k$ and $A\le u\le U<2u$, every other positive multiple of
$u$ exceeds $U$. Its class contributes exactly $|\kappa_u E(V)|$
to $C(Y)$. Taking magnitudes prevents any other class from reducing
this [lower bound](analytic/ClassSingle.lean).

Take $s=2^n\ge2$ and $L=3s$. Such levels
[occur beyond any height](analytic/ClassHeights.lean). For example,
$m=\lfloor\exp(3s-1)\rfloor+1$ has this level.
[Eventually](analytic/ShiftLimit.lean) $R=\lfloor K^3/Q\rfloor$,
and the [front pair](analytic/FrontInterval.lean) satisfies
$R<d<e\le R+L/4$. Choose

$$
q=64s,\qquad i=64s^2,\qquad u=qi=4096s^3=2^{12+3n}.
$$

The [range calculation](analytic/ClassFamily.lean) gives $i\le R$
and $A\le u\le U<2u$. Only one divisor of this power of two lies
inside the band $[Q,2Q]$, namely $q$. Neither new endpoint $Qd,Qe$
is a power of two, since both are divisible by three. The jump in
the band weight at $q$ is three times the removal weight of $q/4$.
For these powers of two the removal weights of $q/4$ and $i$ are
$q/8$ and $i/2$. The [exact coefficient](analytic/ClassPower.lean)
is therefore $3qi/16=768s^3$.

$$
768s^3 |E(V)|\le C(Y)\le C(H)+o(S).
$$

Since $\log m<3s$, [Lean proves](analytic/ClassTest.lean) that
**if the class bound holds**, every sufficiently large $m$ in this family satisfies

$$
|E(V)|\log m\le C m
$$

for one fixed constant $C$. Here $A$ has order $(\log m)^3$, so
$V$ has order $m^2/(\log m)^3$ and $\log V$ has order $\log m$.
In those variables the requirement is $|E(V)|=O(\sqrt{V\log V})$
at these particular endpoints. The argument gives no such estimate
at arbitrary integers.

## What would suffice?

For $t=\lfloor(A-1)/u\rfloor$, each row past $V$ has quotient at
most $t$. Write the odd indicator as an alternating sum and collect
the rows for each quotient. This gives a [finite formula](analytic/ClassQuotient.lean)

$$
B_u=(-1)^t E(V)+2\sum_{q=1}^{t}(-1)^{q+1}
E\!\left(\left\lfloor\frac{N}{uq}\right\rfloor\right).
$$

Thus the only denominators we need are $Q\le b\le A$. For one
height let $D_m$ be the largest $\sqrt b\,|E(\lfloor N/b\rfloor)|$
on this list. Since $u\le 2A$, a [telescoping estimate](analytic/ClassRoot.lean)
for the sum of $1/\sqrt q$ gives

$$
|B_u|\le D_m\left(\frac1{\sqrt A}+2\sum_{q=1}^t\frac1{\sqrt{uq}}\right)
\le \frac{6D_m\sqrt A}{u}.
$$

Use the same boundary estimate again. The
[sufficient condition in Lean](analytic/ClassSufficient.lean) follows from

$$
C(Y)\le 5844\, D_m\sqrt A\,(1+\log K)^4.
$$

For comparison, $A$ has order $K^3$ for all sufficiently large $m$.
At $b=A$ on the special levels the necessary test allows a weighted
error of order $m\sqrt{\log m}$. The sufficient test asks for
$D_m=O(m\sqrt{\log m}/(1+\log K)^4)$ **across the entire list at
every large height**. Both the extra factor and the range matter.
This estimate discards all the signs between quotient endpoints.
The [repeated endpoint calculation](REPEAT.md) now combines equal
denominators inside each class. It removes three of the four powers
in the interior and all four at the shared endpoint.

## Why the two examples look small

The sign convention for the starting value is $T(0)=-\sum_u H_u/2$.
For $u=131{,}072=2^{17}$, both examples have $\kappa_u=24{,}576$.
The table gives signed percentages of $S$, rounded independently.

| $m$ | $V$ | Endpoint $-\kappa_u E(V)/2$ | Alternating $\kappa_u F(n_u)$ | Total $-H_u/2$ |
|---:|---:|---:|---:|---:|
| 69,694,507 | 59,591,759,366 | +12.3702% | −12.8066% | **−0.4364%** |
| 87,931,248 | 84,515,542,163 | +12.0551% | −12.4632% | **−0.4082%** |

Both examples have $L=19$. They illustrate the isolated class at
finite heights. The infinite family above uses different levels.
The alternating term is appreciable in each example even though its
total absolute cost divided by $S$ tends to zero. The data give no
uniform bound.

## Reproduce

~~~sh
python3 class_checks.py
python3 class_figure.py
(cd analytic && ./verify.sh)
~~~

To regenerate the [scan](class-endpoint.csv) on a machine with several
gigabytes of memory, run

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp class_endpoint.cpp -o /tmp/class-endpoint
/tmp/class-endpoint > /tmp/class-endpoint.csv
python3 class_checks.py /tmp/class-endpoint.csv
~~~

The [scanner](class_endpoint.cpp) uses the earlier sieve and
[log enclosures](mix_log.hpp). For each of the 6,411 and 7,381
nonzero widths at or above $A$ it evaluates the odd quotients in
blocks beyond the square root. The [checker](class_checks.py)
reconstructs the widths, checks the fixed-point enclosures in
billionths and compares class 17 with the separately split
[half-period scan](common-half.csv). The two scans share the prime
and logarithm routines. The [Lean audit](analytic/README.md) uses
none of the numerical results.
