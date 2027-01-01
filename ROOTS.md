# Can different leading partitions have the same raw polynomial?

For every height $k\ge400$ and **every** surplus $0\le r\le k$,
the raw monic polynomials of the leading partitions are distinct.
The threshold is just a convenient sufficient bound. This claim
is independent of which partitions win. It lets us count distinct
numerators in the [winning formula](WINNERS.md) once we know
which partitions can win. This written argument awaits independent
review.

## Reading offsets from roots

Use the [offsets and steps](TYPES.md#1-how-a-triple-gives-a-power)
$x_i-x_{i+1}=g_ic_i$ and write
$P(z)=\prod_{i=0}^k(z-x_i)$. For the raw polynomial $F$, unrolling
the [column recurrence](QUASI.md#one-step-per-distinct-row-size)
and taking partial fractions gives

$$
\begin{aligned}
\frac{F(z)}{P(z)}
&=\frac1{z-x_0}+\sum_{i=0}^{k-1}\frac{g_i}{(z-x_i)(z-x_{i+1})}\\
&=\frac{1+\beta}{z-x_0}-\sum_{i=1}^k\frac{b_i}{z-x_i},
\end{aligned}
$$

where $\beta=1/c_0$, $b_i=1/c_{i-1}-1/c_i$ for $1\le i<k$ and
$b_k=1/c_{k-1}$. All $b_i$ are positive since $c_i$ strictly increase.
Their sum is $\beta\le1$. The quotient has a zero between
$x_{i+1}$ and $x_i$ for $1\le i<k$, since the limits are negative
infinity on the left and positive infinity on the right. There is a
negative zero as well, since the quotient is asymptotic to $1/z$
at negative infinity and goes to positive infinity just below $x_k=0$.
All residues are nonzero, so no pole is cancelled.
These account for all $k$ roots of $F$. Thus the $i$th largest root
is the one in $(x_{i+1},x_i)$ for $1\le i<k$.

Put $A=\lceil4\sqrt k\rceil$. If $A\le j<k$ and there is no repeat
of size $k-j$, we claim the $j$th largest root lies in
$(x_j-1,x_j)$. In particular, rounding this root upward recovers
$x_j$. Let $e_d$ count repeats of size $d$. Then

$$
b_i=\frac{2(1+e_{k-i})}{c_{i-1}c_i}
\le\frac{2(1+e_{k-i})}{4i^2-1}
\qquad (1\le i<k).
$$

Set $Z=x_j-1$. We have $x_0-Z\le j^2+2k+1$ by the offset formula
and $x_i-Z\ge j^2-i^2+1$ for $i<j$ by the step formula. Drop the
negative summands for $i>j$. For $i<j$ use

$$
\frac{b_i j^2}{x_i-Z}\le b_i+\frac{2(1+e_{k-i})}{3(j^2-i^2)}.
$$

The total of the repeat counts here is at most $k/(k-j+1)$.
For the ordinary summands use $j^2-i^2\ge j(j-i)$ and for the
repeat terms $j^2-i^2\ge2j-1$. Writing $H_m=\sum_{h=1}^m1/h$
gives

$$
j^2\frac{F(Z)}{P(Z)}
\le -1+\frac{2(2k+1)}{j^2+2k+1}
+\frac{2j^2}{4j^2-1}
+\frac23\left(\frac{H_{j-1}}j+
\frac{k}{(k-j+1)(2j-1)}\right)<0.
$$

Indeed $j\ge80$, $j^2\ge16k$, and $k/(k-j+1)\le(j+1)/2$.
The positive terms are at most $1/4$, $0.501$ and
$2(0.068+0.255)/3$ respectively, using $H_{j-1}\le1+\log j$.
This proves the claim by the positive limit at $x_j$ from below.

## Recovering the remaining offsets

For $i\ge1$ a step length determines both $g_i$ and $c_i$.
Indeed write $c_i=2i+1+2t_i$, with $t_i$ repeats reaching that step.
We have $t_i\le k/(k-i)<2i+1$, and if $t_i>0$, the budget forces
$g_i=1$. Thus a length divisible by $2i+1$ has $t_i=0$ and
$c_i=2i+1$. Every other length has $g_i=1$.

Suppose two candidates have the same $F$. The root argument gives
identical offsets from index $A$ onward, apart from at most
$2\sqrt{2k}$ repeat thresholds across the two candidates. Indeed a
list with $m$ different repeats costs at least $m(m+1)/2$. Index $k$
always has offset zero.

Let $Q$ be the product of $z-x_i$ at the known common indices, and
write $P_X=Q R_X$, $P_Y=Q R_Y$. The two monic polynomials $R_X,R_Y$
have the same degree $M\le A+2\sqrt{2k}$. At each index
$A+1\le j<k$ with all three indices $j-1,j,j+1$ known, the preceding
step calculation shows that $b_j$ agrees. Hence

$$
F(x_j)=-b_j Q'(x_j)R_X(x_j)=-b_j Q'(x_j)R_Y(x_j).
$$

Since $b_j Q'(x_j)$ is nonzero, these are matching values of $R_X,R_Y$.
There are at least $k-A-1-6\sqrt{2k}\ge M$ such indices, because
each unknown threshold spoils at most three. The inequality follows
from $k\ge400$ and $A\le4\sqrt k+1$. The difference has degree
at most $M-1$ unless zero. It follows that $R_X=R_Y$.

All offsets now agree in decreasing order. The step calculation gives
all size gaps except possibly $g_0$. But the largest size is $2b-x_0$,
the sum of all size gaps, so $g_0$ also agrees. Recover the multipliers
by dividing out these gaps. Their successive counts $t_i$ determine
the repeat multiplicities, and the gaps determine all raises.
The two candidates coincide.

## Consequence for the winning formula

For sufficiently large $k$ and $r\le k^{0.51}$ the stronger assertion
in [the range proof](RANGE.md#the-result-and-its-limits) makes each
leading partition a strict winner on some progression. There are
therefore exactly

$$
\sum_{v=0}^r p(v)p(r-v)
$$

different monic numerators among winning branches, where $p$ is
the partition count and $p(0)=1$. Each pair of cost lists is counted
once, splitting the surplus into total repeat cost $v$ and total
raise cost $r-v$. A branch $F/d$ determines $d$ by its leading
coefficient, hence also $F$. The number of distinct winning
polynomials is at least this large, since one numerator may win
with several divisors.

For an elementary lower bound put $m=\lfloor\sqrt{4r+3}\rfloor-1$
for $r\ge1$. Take two initial segments of cost sizes, one per
list, with a total of $m$ types split as evenly as possible. Their
sum is at most $r$. Choose any subset of the $m-1$ types other
than a reserved unit raise. Fill the unspent cost with unit raises.
This gives $2^{m-1}$ distinct candidates, hence at least that many
different winning polynomials in the stated range.

### Several divisors per winning partition

In fact each numerator occurs with at least
$1+\lfloor0.48\log_2 k\rfloor$ different winning divisors under
the same large-height hypotheses. To see this, vary just the
coordinate at two. In the common central interval
$I=[r+1,k-r-1]$, choose

$$
n\equiv C-2^{2t+1}\pmod{2^L},\qquad
0\le t\le\lfloor0.48\log_2 k\rfloor,
$$

where $C=k^2+2\sum v$ and $L=2\lfloor\log_2(2b)\rfloor$ is the
valuation cap. For $i\in I$ the valuation of $n-x_i$ is
$\min(2v_2(i),2t+1)$ since the two orders have different parity.
As $t$ increments, the central sum increases by at least
$\lfloor |I|/2^{t+1}\rfloor$, counting all multiples of $2^{t+1}$.
The $2r+2$ remaining positions and the largest omission affect
the change by at most $(2r+4)L$. This is $O(k^{0.51}\log k)$,
smaller than the $\gg k^{0.52}$ central gain for large $k$.
Thus the divisor valuations at two strictly increase with $t$.

In particular two divides the combined period. The range argument
with reserved prime two gives a fixed choice at the other primes
that makes this candidate win strictly for all these residues.
Consequently every numerator contributes at least the stated
number of different winning polynomials.

## Checks

Run `python3 root_checks.py` from the repository root. The script
uses exact polynomial evaluations on nine lists at height 400,
including both extreme unit lists and a list with 27 repeat sizes.
It verifies the size gaps, the identities at all interior offsets
and 2,831 sign changes inside the predicted unit intervals. These
checks exercise the proof and do not enter its general argument.
