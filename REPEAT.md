# Can repeated endpoints close the gap?

**They close part of it.** In the two examples the bound obtained by
charging every occurrence separately falls by about 79% and 81% once
equal endpoints in each class are combined. The exact class totals
are unchanged. What improves is the estimate we can prove for them.

At large heights the [previous sufficient test](CLASS.md) lost four
powers of $1+\log K$. We can remove all four at the common endpoint
and three in the interior. The remaining factor of $\log K$ is
unavoidable **if the only information about distinct errors is a
common pointwise bound**. Whether the actual prime errors cancel
across distinct endpoints remains open.

![Two terms at denominator 2,560 cancel in class 9. Four terms at 4,096 remain in separate classes. The bound drops from 54.81 to 11.46 and from 55.90 to 10.83.](figures/repeat-endpoints.svg)

## One endpoint, two ways to reach it

Take a square $N=m^2$. The sample at denominator $b$ is the sum of
$\log p$ over primes up to $\lfloor N/b\rfloor$, less that endpoint.
Call the sample $x_b$. If two widths use the same $b$, they multiply
**exactly the same number**.

In both scans, width 512 reaches 2,560 at its fifth multiple and
width 2,560 reaches it at the first. Both widths contain exactly nine
factors of two. The two terms in class 9 are $384x_{2560}$ and
$-384x_{2560}$. Their sum is zero for every possible sample.

At denominator 4,096 the coefficients are $-384,-384,-768,+1536$.
They also add to zero, but they occupy four different classes.
The [class cost](COMMON.md) takes an absolute value for each class,
so we cannot cancel these four terms against each other in that cost.

## What survives in general?

Keep the [endpoint notation](CLASS.md). We use $L=1+\lfloor\log m\rfloor$,
$K=5L-1$, $Q=15L$, the old depth $R$, the first surviving pair $d,e$,
the width limit $U=2QR$ and the common denominator $A=Qe$.
Let $\nu(u)$ count factors of two in $u$ and let $\kappa_u$ denote its
[merged width coefficient](analytic/UpperWeights.lean).
For each class $k$ the exact coefficients are

$$
\begin{aligned}
D_{k,b} &= 2\!\sum_{u\mid b,\ \nu(u)=k}\kappa_u(-1)^{b/u+1}
&& (1\le b<A),\\
D_{k,A} &= \sum_{1\le u\le U,\ \nu(u)=k}
   \kappa_u(-1)^{\lfloor(A-1)/u\rfloor}.
\end{aligned}
$$

For the admissible front pair $e\le2R$, so $A\le U$. At large heights
$N>A^2$, so two different denominators up to $A$ give different
integer endpoints. Indeed $N/b-N/(b+1)>1$ for $1\le b<A$.
[Reindexing the quotient sum](analytic/RepeatGroup.lean) gives
the [exact cost](analytic/RepeatCost.lean)

$$
C(Y)=\sum_k\left|\sum_{b=1}^A D_{k,b} x_b\right|,
\qquad D_{k,A}+\sum_{b<A}D_{k,b}=\sum_{\nu(u)=k}\kappa_u.
$$

The second identity follows by setting every sample to one. Each
width's alternating terms then add to its original coefficient.

The surprising part is how few of the interior coefficients survive.
Write $w_p$ for the band weight, extended by zero outside $Q\le p<2Q$,
and $J_p=w_{p-1}-w_p$ for each jump from $Q$ through $2Q$.
The [front extension](analytic/RepeatFront.lean) applies when
$e\le2R$ and $Qe\le(Q+1)d$. Both hold
[eventually](analytic/FrontInterval.lean). The correction at $Qd$
supplies the only missing nonzero row needed before $A$.

For a fixed jump location $p\mid b$ write $b/p=2^t v$ with $v$ odd.
At class $k=\nu(p)+i$, the relevant row indices have the form
$2^i z$ with $z\mid v$ and $0\le i\le t$. Their
[removal weights](analytic/FrontWeight.lean) are $c_i\mu(z)$, where
$c_0=1$ and $c_i=2^{i-1}$ for $i\ge1$. The quotient sign is fixed
throughout the class. Thus the [odd divisor sum](analytic/RepeatOdd.lean)
is a multiple of $\sum_{z\mid v}\mu(z)$, which vanishes unless $v=1$.

**Only doublings of a band endpoint can survive.** At $b=p2^t<A$ the
jump contributes the following list of coefficients, starting in
class $\nu(p)$.

$$
2J_p(-c_0,-c_1,\ldots,-c_{t-1},c_t).
$$

At $t=0$ the list consists of $2J_p$ alone. Add both sources if
$Q$ and $2Q$ reach the same denominator. Lean verifies the
[signs](analytic/RepeatSign.lean) and the [full formula and vanishing
outside these sequences](analytic/RepeatSparse.lean). This reduces
the possible interior denominators from order $K^3$ to at most
$(Q+1)(1+\lfloor\log_2 e\rfloor)=O(K\log K)$.

## How much can the bound improve?

Give every denominator one freely chosen value with $|x_b|\le1/\sqrt b$.
Use that same value in every class that reaches it. This is a test of
the coefficients. The actual prime errors are not assumed to satisfy
this normalization.

| Cost divided by $\sqrt A$ | $m=69{,}694{,}507$ | $m=87{,}931{,}248$ |
|---|---:|---:|
| Charge every occurrence | 54.807746 | 55.896642 |
| Charge each nonzero class and denominator pair | 11.457699 | 10.833467 |
| Exact worst case, one value per denominator | **7.826352** | **7.359940** |
| Exact worst case, excluding the common endpoint | 7.000796 | 6.680689 |
| Terms before merging | 99,053 | 112,760 |
| Nonzero coefficients after merging | 4,202 | 4,302 |

The first two rows are triangle bounds. To get the third row, choose
a sign for every class and let each endpoint take the sign of its
combined coefficient. [Lean proves](analytic/RepeatCost.lean) the
finite test underlying this equality.

$$
\max_{|x_b|\le1/\sqrt b} \sum_k\left|\sum_b D_{k,b}x_b\right|
=\max_{\varepsilon_k\in\{-1,1\}}\sum_b
\frac{\left|\sum_k\varepsilon_k D_{k,b}\right|}{\sqrt b}.
$$

Reversing every sign preserves the cost. This leaves $2^{17}=131{,}072$
choices in each example. In both, alternating signs attain the interior
maximum. Class 17 has no interior term. Starting with alternating signs
on all 18 classes, reversing the signs in classes 16 and 17 gives the
full maximum. These maximizers are finite observations.

## Where does the gap remain?

The [paper proof](REPEAT-BOUNDS.md) gives matching upper and lower
bounds of order $\sqrt A\log K$ for the exact worst case above. The
common endpoint by itself costs $O(\sqrt A)$. The proof uses an
[unconditional Mertens bound by Lee and Leong](https://arxiv.org/pdf/2208.06141#page=2)
for the latter step. The interior lower bound uses the
[alternating sign calculation](analytic/RepeatWitness.lean) and an
elementary count of allowed band locations. The asymptotic estimates
have yet to be formalized in Lean.

For the actual errors, let $D_{\rm in}$ be the maximum of
$\sqrt b\,|x_b|$ over the surviving interior denominators. We obtain

$$
C(Y)\ll A|x_A|+\sqrt A\log K\,D_{\rm in}.
$$

The [equivalence](analytic/ClassBound.lean) transfers boundedness on
the scale $S=m(\log m)^2$ from $C(Y)$ to the original class cost.
It would now suffice to show

$$
|x_A|=O(m/\log m),\qquad
D_{\rm in}=O\!\left(\frac{m\sqrt{\log m}}{\log K}\right).
$$

The first scale matches the necessary condition on the special
levels, though here it is needed at every sufficiently large height.
The second still loses a factor of $\log K$, of order $\log\log m$.
The artificial values that force this loss give no counterexample
for primes. [Keeping the errors at $b,2b,4b,\ldots$ together](NEST.md)
reveals an exact cancellation and a class that survives it. A uniform
bound on the surviving reading would already imply RH.

## Reproduce

~~~sh
python3 repeat_checks.py
python3 repeat_figure.py
(cd analytic && ./verify.sh)
~~~

The [checker](repeat_checks.py) compares the quotient expansion with
the doubling formula and conservation identity, using integer
coefficients in both calculations. It also checks ten synthetic cases
with gaps in the first surviving pair. The [saved table](repeat-endpoints.csv)
has one row per class and a total at $k=-1$. The total rows include
maximizing sign masks. A set bit means a negative sign. The search
uses integer bounds on reciprocal square roots to separate the
maxima and certify the twelve displayed decimal places.
